import TruthMines.LehmerMahlerThueAndBiluFreeBounds.OddBoundaryDoubledLifts

/-!
# Explicit Bilu-Free Single-Class Mahler Measure Constants and Non-Reciprocal `(3, 2)` Record

In *On Lehmer's Problem* (`arXiv:2610.33631v1`, October 2026), Piyush Kumar Jha and R. Thangadurai
establish `Theorem 1.1` qualitatively via Bilu equidistribution and give an effective five-term
equidistribution lower bound in `Corollary 1.1` alongside explicit resultant constants in selected
residue classes (`Theorem 1.2`). This module proves a new record bound at `(m, r) = (3, 2)` and
constructs a self-contained elementary resultant constant `biluFreeSingleClassConstant m r > 1`
across every modulus `m ≥ 2` and every residue `r ∈ ℤ` that strictly exceeds the two-term
`Corollary 1.1` upper envelope `exp(jhaThangaduraiEtaEnvelope m δ) = exp(min(log(3 / 2), Δ / 40))`
across all `2 ≤ singleClassDelta m r` with `2 * singleClassDelta m r < m`:

1. **`single_class_2_mod_3_nonreciprocal_mahler_bound` (New Record at `(m, r) = (3, 2)`)**:
   Jha and Thangadurai (`Theorem 1.2` and `Theorem 6.2`) paired `(1 + X)(1 - X^d)` with two
   anti-reciprocal shifts of joint unit-torus supremum `12√3 ≈ 20.7846`, obtaining
   `c_{2, 3} ≥ (3√3 / 4)^(2 / 9) ≈ 1.059862`. By breaking reciprocity in the auxiliary shifts —
   pairing `H₁(X) = (1 + X)(1 - X^d)` with `L_A(X) = (-2 + X) - X^d (1 + X)` (`L_A(-2) = 2^d - 4 > 0`
   for even `d ≥ 4`) and `L_C(X) = (1 - 2X) - X^d (1 + X)` (`L_C(1) = -3 ≠ 0`) — we halve the squared
   torus supremum from `432` to `216` via an exact polynomial SOS identity, proving
   `(3 / 2)^d ≤ M(P)^(2d + 2)` and `(3 / 2)^(2 / 5) ≤ M(P)` (`≈ 1.17607902`) for all `P ∈ 𝒫_{3, 2}`.
2. **Self-Contained Helper Branches (`single_class_0_bernoulli_mahler_bound`,
   `single_class_1_bernoulli_mahler_bound`, & `single_class_mod_5_paired_bound`)**:
   Supplies self-contained pure-kernel re-proofs of known helper branches used inside
   `biluFreeSingleClassConstant`: `Real.sqrt (m^2 + 1) / 2 ≤ M(P)` for `r ≡ 0 (mod m)` (`m ≥ 2`,
   re-proving Jha–Thangadurai Lemma 3.1), `((m^2 + 1) / 4)^d ≤ M(P)^(2(d + 1))` and
   `(Real.sqrt (m^2 + 1) / 2)^(4 / 5) ≤ M(P)` for `r ≡ 1 (mod m)` (`m ≥ 2`, re-proving the
   Borwein–Dobrowolski–Mossinghoff degree-wise bound from Jha–Thangadurai Theorem 2.4 combined with
   `d = 2` quadratic elimination), and `2^d ≤ M(P)^(2d + 2)` with `2^(2 / 5) ≤ M(P)` (`≈ 1.3195`) at
   `m = 5, r ∈ {3, 4}` (where Jha–Thangadurai Theorems 1.2, 5.1, and 6.1 already prove the same
   degree-wise bound for `d ≥ 6` together with the stronger uniform constant `2^(3 / 7) ≈ 1.3459` via
   a dedicated `d = 4` analysis).
3. **`biluFreeSingleClassConstant_gt_one_and_le_mahlerMeasure` &
   `jhaThangaduraiCorollary11_lt_biluFreeSingleClassConstant`**:
   Constructs `biluFreeSingleClassConstant m r > 1` bounding `M(P)` from below for every `m ≥ 2`,
   `r ∈ ℤ`, and `P ∈ 𝒫_{m, r}`, and proves via Bernoulli's inequality that it strictly exceeds the
   two-term `Corollary 1.1` upper envelope `exp(jhaThangaduraiEtaEnvelope m δ)` (and hence the
   five-term `Corollary 1.1` constant) across all `δ ≥ 2` with `2δ < m`. Note that
   `biluFreeSingleClassConstant` is a closed-form `Corollary 1.1`-dominating formula rather than a
   pointwise best-known record across every specialized residue class (for example, Jha–Thangadurai
   Theorems 1.2, 5.1, and 6.1 prove `2^(3 / 7) ≈ 1.3459 > 2^(2 / 5) ≈ 1.3195` at `m = 5, δ = 2` and
   stronger `r = 3` bounds for `m ≥ 11`, and `TruthMines.LehmerMahlerCongruenceBounds` proves
   `(49 / 24)^(2 / 5) ≈ 1.3304 > (7 / 6)^(4 / 5) ≈ 1.1312` at `(m, r) ∈ {(7, 3), (7, 6)}`).
-/

set_option autoImplicit false

open scoped Polynomial
open Polynomial
open TruthMines.LehmerMahlerCongruenceBounds

namespace TruthMines.LehmerMahlerThueAndBiluFreeBounds

/-! ## Non-reciprocal triple-lift sharpening `(3 / 2)^(2 / 5)` at `(m, r) = (3, 2)` -/

private lemma eval_coeff_zero_eq_zero_of_monic_neg_lead_resultant_zero {P H : ℤ[X]}
    (hP : IsLehmerCandidate P) (hHdeg : H.natDegree ≤ P.natDegree + 1)
    (hlead : H.coeff (P.natDegree + 1) = -1)
    (hres0 : P.resultant H P.natDegree (P.natDegree + 1) = 0) :
    H.eval (H.coeff 0) = 0 := by
  let φQ := Int.castRingHom ℚ
  let φC := Int.castRingHom ℂ
  set d : ℕ := P.natDegree
  have hd2 : 2 ≤ d := hP.twoLeDeg
  have hprod : ((((P.map φC).roots).map (H.map φC).eval).prod : ℂ) = 0 := by
    rw [← complex_resultant_eq_prod_eval_of_monic P H (d + 1) hP.monic hHdeg, hres0, Int.cast_zero]
  rw [Multiset.prod_eq_zero_iff] at hprod
  rcases Multiset.mem_map.mp hprod with ⟨α, hαroot, hHα⟩
  have hPα : (P.map φC).eval α = 0 := (mem_roots (hP.monic.map φC).ne_zero).mp hαroot
  have hPQ_irred : Irreducible (P.map φQ) :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hP.monic).mp hP.irreducible
  have hdvdQ : P.map φQ ∣ H.map φQ := by
    by_contra hndvd
    rcases hPQ_irred.coprime_iff_not_dvd.mpr hndvd with ⟨A, B, hAB⟩
    have hABC := congrArg (fun F : ℚ[X] ↦ (F.map (algebraMap ℚ ℂ)).eval α) hAB
    have hmapP : (P.map φQ).map (algebraMap ℚ ℂ) = P.map φC := by rw [Polynomial.map_map]; congr 1
    have hmapH : (H.map φQ).map (algebraMap ℚ ℂ) = H.map φC := by rw [Polynomial.map_map]; congr 1
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, hmapP, hmapH,
      eval_add, eval_mul, eval_one, hPα, hHα, mul_zero, add_zero] at hABC
    exact zero_ne_one hABC
  rcases hdvdQ with ⟨L, hL⟩
  have hHQ_deg : (H.map φQ).natDegree = d + 1 := by
    refine le_antisymm (natDegree_map_le.trans hHdeg) (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [coeff_map, hlead]; simp [φQ]
  have hL_ne : L ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hL; rw [hL, natDegree_zero] at hHQ_deg; omega
  have hL_deg : L.natDegree = 1 := by
    have hmul := Polynomial.natDegree_mul (hP.monic.map φQ).ne_zero hL_ne
    rw [← hL, hHQ_deg, hP.monic.natDegree_map φQ] at hmul
    omega
  have hL_form : L = C (L.coeff 1) * X + C (L.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hL_deg.le
  have hL0 : L.coeff 0 = (H.coeff 0 : ℚ) := by
    have hc0 := congrArg (fun F : ℚ[X] ↦ F.coeff 0) hL
    simp only [mul_coeff_zero, coeff_map, hP.coeff_zero_eq_one, eq_intCast,
      Int.cast_one, one_mul] at hc0
    exact hc0.symm
  have hL1 : L.coeff 1 = -1 := by
    have hld : (H.map φQ).leadingCoeff = (P.map φQ).leadingCoeff * L.leadingCoeff := by
      rw [hL, Polynomial.leadingCoeff_mul]
    rw [← Polynomial.coeff_natDegree, hHQ_deg, coeff_map, hlead,
      (hP.monic.map φQ).leadingCoeff, one_mul, ← Polynomial.coeff_natDegree, hL_deg] at hld
    simpa [φQ] using hld.symm
  have hL_eq : L = ((C (H.coeff 0) - X : ℤ[X]).map φQ) := by
    rw [hL_form, hL1, hL0]
    simp [φQ]
    ring
  rw [hL_eq, ← Polynomial.map_mul] at hL
  have hHZ : H = P * (C (H.coeff 0) - X) := Polynomial.map_injective φQ φQ.injective_int hL
  have hev := congrArg (Polynomial.eval (H.coeff 0)) hHZ
  simp at hev
  exact hev

private lemma norm_sq_LA_half_angle {a b p q : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) (hpq : p ^ 2 + q ^ 2 = 1) :
    ‖(-2 + ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2) -
        ((p : ℂ) + (q : ℂ) * Complex.I) ^ 2 *
          (1 + ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2)‖ ^ 2 =
      9 - 8 * a ^ 2 * q ^ 2 - 24 * a * b * p * q := by
  set u₁ : ℝ := 2 * a ^ 2 - 1
  set v₁ : ℝ := 2 * a * b
  set u₂ : ℝ := 1 - 2 * q ^ 2
  set v₂ : ℝ := 2 * p * q
  have hz_eq : ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2 =
      (u₁ : ℂ) + (v₁ : ℂ) * Complex.I := by
    have hb2 : (b : ℂ) ^ 2 = 1 - (a : ℂ) ^ 2 := by
      have : b ^ 2 = 1 - a ^ 2 := by linarith
      exact_mod_cast this
    calc
      ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2
          = (a : ℂ) ^ 2 - (b : ℂ) ^ 2 + 2 * (a : ℂ) * (b : ℂ) * Complex.I := by
            rw [add_sq, mul_pow, Complex.I_sq]; ring
      _ = (u₁ : ℂ) + (v₁ : ℂ) * Complex.I := by
            dsimp [u₁, v₁]; rw [hb2]; push_cast; ring
  have hw_eq : ((p : ℂ) + (q : ℂ) * Complex.I) ^ 2 =
      (u₂ : ℂ) + (v₂ : ℂ) * Complex.I := by
    have hp2 : (p : ℂ) ^ 2 = 1 - (q : ℂ) ^ 2 := by
      have : p ^ 2 = 1 - q ^ 2 := by linarith
      exact_mod_cast this
    calc
      ((p : ℂ) + (q : ℂ) * Complex.I) ^ 2
          = (p : ℂ) ^ 2 - (q : ℂ) ^ 2 + 2 * (p : ℂ) * (q : ℂ) * Complex.I := by
            rw [add_sq, mul_pow, Complex.I_sq]; ring
      _ = (u₂ : ℂ) + (v₂ : ℂ) * Complex.I := by
            dsimp [u₂, v₂]; rw [hp2]; push_cast; ring
  rw [hz_eq, hw_eq, ← Complex.normSq_eq_norm_sq]
  have hre : ((-2 + ((u₁ : ℂ) + (v₁ : ℂ) * Complex.I)) -
      ((u₂ : ℂ) + (v₂ : ℂ) * Complex.I) *
        (1 + ((u₁ : ℂ) + (v₁ : ℂ) * Complex.I))).re =
      -3 + 4 * a ^ 2 * q ^ 2 + 4 * a * b * p * q := by
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.one_re, Complex.one_im]
    dsimp [u₁, v₁, u₂, v₂]
    ring
  have him : ((-2 + ((u₁ : ℂ) + (v₁ : ℂ) * Complex.I)) -
      ((u₂ : ℂ) + (v₂ : ℂ) * Complex.I) *
        (1 + ((u₁ : ℂ) + (v₁ : ℂ) * Complex.I))).im =
      4 * a * b * q ^ 2 - 4 * a ^ 2 * p * q := by
    simp only [Complex.add_re, Complex.add_im, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.im_ofNat, Complex.one_re, Complex.one_im]
    dsimp [u₁, v₁, u₂, v₂]
    ring
  rw [Complex.normSq_apply, hre, him]
  have h1 : (a ^ 2 + b ^ 2) * (p ^ 2 + q ^ 2) = 1 := by rw [hab, hpq, mul_one]
  calc
    (-3 + 4 * a ^ 2 * q ^ 2 + 4 * a * b * p * q) * (-3 + 4 * a ^ 2 * q ^ 2 + 4 * a * b * p * q) +
        (4 * a * b * q ^ 2 - 4 * a ^ 2 * p * q) * (4 * a * b * q ^ 2 - 4 * a ^ 2 * p * q)
        = 9 - 24 * a ^ 2 * q ^ 2 - 24 * a * b * p * q +
            16 * a ^ 2 * q ^ 2 * ((a ^ 2 + b ^ 2) * (p ^ 2 + q ^ 2)) := by ring
    _ = 9 - 8 * a ^ 2 * q ^ 2 - 24 * a * b * p * q := by rw [h1]; ring

/-- **Squared Torus Upper Bound `≤ 216` for the Non-Reciprocal Mod-`3` Triple**:
For all `z, w ∈ ℂ` on the unit circle `‖z‖ = ‖w‖ = 1`,
`‖((1 + z) * (1 - w)) * ((-2 + z) - w * (1 + z)) * ((1 - 2 * z) - w * (1 + z))‖ ^ 2 ≤ 216`. -/
theorem nonreciprocal_mod_3_triple_torus_sq_bound {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖((1 + z) * (1 - w)) * ((-2 + z) - w * (1 + z)) * ((1 - 2 * z) - w * (1 + z))‖ ^ 2 ≤ 216 := by
  obtain ⟨a, b, hab, rfl⟩ := exists_unit_sq_of_norm_eq_one hz
  obtain ⟨p, q, hpq, rfl⟩ := exists_unit_sq_of_norm_eq_one hw
  set ζ : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  set η : ℂ := (p : ℂ) + (q : ℂ) * Complex.I
  have hH1_sq : ‖(1 + ζ ^ 2) * (1 - η ^ 2)‖ ^ 2 = 16 * a ^ 2 * q ^ 2 := by
    rw [norm_mul, norm_one_add_unit_sq hab, norm_one_sub_unit_sq hpq, mul_pow, mul_pow, mul_pow,
      sq_abs, sq_abs]
    ring
  have hLA_sq : ‖(-2 + ζ ^ 2) - η ^ 2 * (1 + ζ ^ 2)‖ ^ 2 =
      9 - 8 * a ^ 2 * q ^ 2 - 24 * a * b * p * q :=
    norm_sq_LA_half_angle hab hpq
  have hLC_sq : ‖(1 - 2 * ζ ^ 2) - η ^ 2 * (1 + ζ ^ 2)‖ ^ 2 =
      9 - 8 * a ^ 2 * q ^ 2 + 24 * a * b * p * q := by
    set ζbar : ℂ := (a : ℂ) + ((-b : ℝ) : ℂ) * Complex.I
    have hab_neg : a ^ 2 + (-b) ^ 2 = 1 := by linarith
    have hmul1 : ζ * ζbar = 1 := by
      dsimp [ζ, ζbar]
      have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
      push_cast
      calc
        ((a : ℂ) + (b : ℂ) * Complex.I) * ((a : ℂ) + -(b : ℂ) * Complex.I)
            = (a : ℂ) ^ 2 - (b : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
        _ = 1 := habC
    have hfac : (1 - 2 * ζ ^ 2) - η ^ 2 * (1 + ζ ^ 2) =
        ζ ^ 2 * ((-2 + ζbar ^ 2) - η ^ 2 * (1 + ζbar ^ 2)) := by
      have hzz : ζ ^ 2 * ζbar ^ 2 = 1 := by rw [← mul_pow, hmul1, one_pow]
      calc
        (1 - 2 * ζ ^ 2) - η ^ 2 * (1 + ζ ^ 2)
            = (ζ ^ 2 * ζbar ^ 2 - 2 * ζ ^ 2) - η ^ 2 * (ζ ^ 2 * ζbar ^ 2 + ζ ^ 2) := by
              rw [hzz]
        _ = ζ ^ 2 * ((-2 + ζbar ^ 2) - η ^ 2 * (1 + ζbar ^ 2)) := by ring
    have hζ_norm : ‖ζ ^ 2‖ = 1 := by
      rw [norm_pow, norm_unit_complex_eq_one hab, one_pow]
    rw [hfac, norm_mul, hζ_norm, one_mul, norm_sq_LA_half_angle hab_neg hpq]
    ring
  rw [norm_mul, norm_mul, mul_pow, mul_pow, hH1_sq, hLA_sq, hLC_sq]
  set u : ℝ := a ^ 2 * q ^ 2
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  have ha_le1 : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
  have hq_le1 : q ^ 2 ≤ 1 := by nlinarith [sq_nonneg p]
  have hu_le1 : u ≤ 1 := by
    dsimp [u]
    calc
      a ^ 2 * q ^ 2 ≤ 1 * 1 := mul_le_mul ha_le1 hq_le1 (sq_nonneg q) zero_le_one
      _ = 1 := one_mul 1
  have hprod_le :
      (16 * a ^ 2 * q ^ 2) * (9 - 8 * a ^ 2 * q ^ 2 - 24 * a * b * p * q) *
          (9 - 8 * a ^ 2 * q ^ 2 + 24 * a * b * p * q) ≤
        16 * u * (9 - 8 * u) ^ 2 := by
    have hid :
        (16 * a ^ 2 * q ^ 2) * (9 - 8 * a ^ 2 * q ^ 2 - 24 * a * b * p * q) *
            (9 - 8 * a ^ 2 * q ^ 2 + 24 * a * b * p * q) =
          16 * u * (9 - 8 * u) ^ 2 - 16 * u * (24 * a * b * p * q) ^ 2 := by
      dsimp [u]; ring
    rw [hid]
    have hnn : 0 ≤ 16 * u * (24 * a * b * p * q) ^ 2 := by positivity
    linarith
  have h216 : 16 * u * (9 - 8 * u) ^ 2 ≤ 216 := by
    have hsos : 216 - 16 * u * (9 - 8 * u) ^ 2 = 8 * (8 * u - 3) ^ 2 * (3 - 2 * u) := by ring
    have hpos : 0 ≤ 8 * (8 * u - 3) ^ 2 * (3 - 2 * u) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
    linarith
  exact hprod_le.trans h216

/-- **New Non-Reciprocal Triple-Lift Record at `(m, r) = (3, 2)`**:
Every `P ∈ 𝒫_{3, 2}` satisfies `((3 : ℝ) / 2) ^ P.natDegree ≤ M(P) ^ (2 * P.natDegree + 2)` and
`((3 : ℝ) / 2) ^ (2 / 5) ≤ M(P)` (`≈ 1.17607902`, strictly improving Jha–Thangadurai Theorem 6.2's
`(3√3 / 4)^(2 / 9) ≈ 1.059862`). -/
theorem single_class_2_mod_3_nonreciprocal_mahler_bound {P : ℤ[X]}
    (hP : InSingleResidueClass 3 2 P) :
    ((3 : ℝ) / 2) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (2 * P.natDegree + 2) ∧
      ((3 : ℝ) / 2) ^ ((2 : ℝ) / 5) ≤ intMahlerMeasure P := by
  set d : ℕ := P.natDegree
  have hd2 : 2 ≤ d := hP.1.twoLeDeg
  have hpow : ((3 : ℝ) / 2) ^ d ≤ (intMahlerMeasure P) ^ (2 * d + 2) := by
    rcases eq_or_lt_of_le hd2 with hdeg2 | hdeg_gt2
    · have hd_eq2 : P.natDegree = 2 := hdeg2.symm
      have hM3 : (3 : ℝ) ≤ intMahlerMeasure P :=
        single_class_2_mod_3_quadratic_floor hP hd_eq2
      change ((3 : ℝ) / 2) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (2 * P.natDegree + 2)
      rw [hd_eq2]
      calc
        ((3 : ℝ) / 2) ^ 2 ≤ (3 : ℝ) ^ (2 * 2 + 2) := by norm_num
        _ ≤ (intMahlerMeasure P) ^ (2 * 2 + 2) := pow_le_pow_left₀ (by norm_num) hM3 _
    · have hd4 : 4 ≤ d := by rcases hP.1.evenDeg with ⟨t, ht⟩; omega
      set H₁ : ℤ[X] := (1 + X) * (1 - X ^ d)
      set LA : ℤ[X] := (-C (2 : ℤ) + X) - X ^ d * (1 + X)
      set LC : ℤ[X] := (1 - C (2 : ℤ) * X) - X ^ d * (1 + X)
      set W : ℤ[X] := H₁ * LA * LC
      obtain ⟨Q₁, hQ₁⟩ := single_class_2_telescoping_mod hP
      have hH1_eq : H₁ = C 3 * Q₁ + P * (1 - X) := hQ₁
      have hLA_mod : LA = C 3 * (Q₁ - 1) + P * (1 - X) := by
        calc
          LA = H₁ - C 3 * 1 := by dsimp [LA, H₁]; simp only [map_ofNat]; ring
          _ = (C 3 * Q₁ + P * (1 - X)) - C 3 * 1 := by rw [hH1_eq]
          _ = C 3 * (Q₁ - 1) + P * (1 - X) := by ring
      have hLC_mod : LC = C 3 * (Q₁ - X) + P * (1 - X) := by
        calc
          LC = H₁ - C 3 * X := by dsimp [LC, H₁]; simp only [map_ofNat]; ring
          _ = (C 3 * Q₁ + P * (1 - X)) - C 3 * X := by rw [hH1_eq]
          _ = C 3 * (Q₁ - X) + P * (1 - X) := by ring
      have hdeg_H1 : H₁.natDegree ≤ d + 1 := by
        dsimp [H₁]
        refine natDegree_mul_le.trans ?_
        have h1 : (1 + X : ℤ[X]).natDegree ≤ 1 := by simp
        have h2 : (1 - X ^ d : ℤ[X]).natDegree ≤ d := by
          simpa using cyclotomic_binomial_sub_natDegree_le 1 d
        omega
      have hLA_exp : LA = C (-2) + C 1 * X + C (-1) * X ^ d + C (-1) * X ^ (d + 1) := by
        dsimp [LA]; rw [pow_succ]; simp [sub_eq_add_neg]; ring
      have hdeg_LA : LA.natDegree ≤ d + 1 := by
        rw [hLA_exp]; exact four_term_lift_natDegree_le (-2) 1 (-1) (-1) (by omega)
      have hLC_exp : LC = C 1 + C (-2) * X + C (-1) * X ^ d + C (-1) * X ^ (d + 1) := by
        dsimp [LC]; rw [pow_succ]; simp [sub_eq_add_neg]; ring
      have hdeg_LC : LC.natDegree ≤ d + 1 := by
        rw [hLC_exp]; exact four_term_lift_natDegree_le 1 (-2) (-1) (-1) (by omega)
      have hdeg_W : W.natDegree ≤ 3 * (d + 1) := by
        dsimp [W]
        have h12 : (H₁ * LA).natDegree ≤ (d + 1) + (d + 1) :=
          natDegree_mul_le.trans (Nat.add_le_add hdeg_H1 hdeg_LA)
        have h123 : (H₁ * LA * LC).natDegree ≤ ((d + 1) + (d + 1)) + (d + 1) :=
          natDegree_mul_le.trans (Nat.add_le_add h12 hdeg_LC)
        omega
      have h1mX : (1 - X : ℤ[X]).natDegree + P.natDegree ≤ d + 1 := by
        have hle1 : (1 - X : ℤ[X]).natDegree ≤ 1 := by
          simpa using cyclotomic_binomial_sub_natDegree_le 1 1
        omega
      have hres1_dvd := pow_dvd_resultant_of_mod_mul P H₁ (1 - X) Q₁ 3 (d + 1) h1mX hH1_eq
      have hresA_dvd := pow_dvd_resultant_of_mod_mul P LA (1 - X) (Q₁ - 1) 3 (d + 1) h1mX hLA_mod
      have hresC_dvd := pow_dvd_resultant_of_mod_mul P LC (1 - X) (Q₁ - X) 3 (d + 1) h1mX hLC_mod
      have hres1_ne : P.resultant H₁ d (d + 1) ≠ 0 := by
        have heq : H₁ = (1 + C 1 * X ^ 1) * (1 - C 1 * X ^ d) := by dsimp [H₁]; simp
        rw [heq]
        exact resultant_ne_zero_of_cyclotomic_roots hP.1 (heq ▸ hdeg_H1)
          (roots_of_cyclotomic_binomial_pair (by norm_num) (by norm_num) le_rfl (by omega))
      have hresA_ne : P.resultant LA d (d + 1) ≠ 0 := by
        intro h0
        have hLA0 : LA.coeff 0 = -2 := by
          rw [hLA_exp, coeff_add, coeff_add, coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero,
            mul_zero, coeff_C_mul, coeff_X_pow,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero,
            coeff_C_mul, coeff_X_pow,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero]
          ring
        have hLAd1 : LA.coeff (d + 1) = -1 := by
          rw [hLA_exp, coeff_add, coeff_add, coeff_add, coeff_C_of_ne_zero (by omega),
            coeff_C_mul, coeff_X, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero,
            coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero,
            coeff_C_mul, coeff_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
          ring
        have hev0 := eval_coeff_zero_eq_zero_of_monic_neg_lead_resultant_zero hP.1 hdeg_LA hLAd1 h0
        rw [hLA0] at hev0
        dsimp [LA] at hev0
        simp only [eval_sub, eval_add, eval_neg, eval_C, eval_X, eval_mul, eval_pow,
          eval_one] at hev0
        have heven_pow : (-2 : ℤ) ^ d = (2 : ℤ) ^ d := hP.1.evenDeg.neg_pow 2
        have hpow16 : (16 : ℤ) ≤ (2 : ℤ) ^ d := by
          calc
            (16 : ℤ) = (2 : ℤ) ^ 4 := by norm_num
            _ ≤ (2 : ℤ) ^ d := pow_le_pow_right₀ (by norm_num) hd4
        rw [heven_pow] at hev0
        omega
      have hresC_ne : P.resultant LC d (d + 1) ≠ 0 := by
        intro h0
        have hLC0 : LC.coeff 0 = 1 := by
          rw [hLC_exp, coeff_add, coeff_add, coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero,
            mul_zero, coeff_C_mul, coeff_X_pow,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero,
            coeff_C_mul, coeff_X_pow,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero]
          ring
        have hLCd1 : LC.coeff (d + 1) = -1 := by
          rw [hLC_exp, coeff_add, coeff_add, coeff_add, coeff_C_of_ne_zero (by omega),
            coeff_C_mul, coeff_X, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero,
            coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero,
            coeff_C_mul, coeff_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
          ring
        have hev0 := eval_coeff_zero_eq_zero_of_monic_neg_lead_resultant_zero hP.1 hdeg_LC hLCd1 h0
        rw [hLC0] at hev0
        dsimp [LC] at hev0
        simp at hev0
      have h1_ge := pow_le_abs_resultant_of_dvd (by norm_num) hres1_dvd hres1_ne
      have hA_ge := pow_le_abs_resultant_of_dvd (by norm_num) hresA_dvd hresA_ne
      have hC_ge := pow_le_abs_resultant_of_dvd (by norm_num) hresC_dvd hresC_ne
      have hresW_eq :
          |(P.resultant W d (3 * (d + 1)) : ℝ)| =
            |(P.resultant H₁ d (d + 1) : ℝ)| *
              |(P.resultant LA d (d + 1) : ℝ)| *
              |(P.resultant LC d (d + 1) : ℝ)| := by
        have hC : ((P.resultant W d (3 * (d + 1)) : ℤ) : ℂ) =
            ((P.resultant H₁ d (d + 1) : ℤ) : ℂ) *
              ((P.resultant LA d (d + 1) : ℤ) : ℂ) *
              ((P.resultant LC d (d + 1) : ℤ) : ℂ) := by
          rw [complex_resultant_eq_prod_eval_of_monic P W (3 * (d + 1)) hP.1.monic hdeg_W,
            complex_resultant_eq_prod_eval_of_monic P H₁ (d + 1) hP.1.monic hdeg_H1,
            complex_resultant_eq_prod_eval_of_monic P LA (d + 1) hP.1.monic hdeg_LA,
            complex_resultant_eq_prod_eval_of_monic P LC (d + 1) hP.1.monic hdeg_LC,
            ← Multiset.prod_map_mul, ← Multiset.prod_map_mul]
          congr 1
          refine Multiset.map_congr rfl fun α _ ↦ ?_
          simp [W, Polynomial.map_mul]
        have hZ : P.resultant W d (3 * (d + 1)) =
            P.resultant H₁ d (d + 1) * P.resultant LA d (d + 1) * P.resultant LC d (d + 1) := by
          exact_mod_cast hC
        rw [hZ, Int.cast_mul, Int.cast_mul, abs_mul, abs_mul]
      have hW_lower : (27 : ℝ) ^ d ≤ |(P.resultant W d (3 * (d + 1)) : ℝ)| := by
        rw [hresW_eq]
        have h27 : (27 : ℝ) ^ d = (3 : ℝ) ^ d * (3 : ℝ) ^ d * (3 : ℝ) ^ d := by
          rw [← mul_pow, ← mul_pow]; norm_num
        rw [h27]
        exact mul_le_mul (mul_le_mul h1_ge hA_ge (by positivity) (abs_nonneg _)) hC_ge
          (by positivity) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have hW_sup : ∀ z : ℂ, ‖z‖ = 1 →
          ‖(W.map (Int.castRingHom ℂ)).eval z‖ ≤ Real.sqrt 216 := by
        intro z hz
        have hw : ‖z ^ d‖ = 1 := by rw [norm_pow, hz, one_pow]
        have hev : (W.map (Int.castRingHom ℂ)).eval z =
            ((1 + z) * (1 - z ^ d)) * ((-2 + z) - z ^ d * (1 + z)) *
              ((1 - 2 * z) - z ^ d * (1 + z)) := by
          dsimp [W, H₁, LA, LC]; simp
        rw [hev, Real.le_sqrt (norm_nonneg _) (by norm_num)]
        exact nonreciprocal_mod_3_triple_torus_sq_bound hz hw
      have hW_upper := abs_resultant_le_sup_pow_mul_intMahlerMeasure_pow P W (3 * (d + 1))
        hP.1.monic hdeg_W (Real.sqrt_nonneg _) hW_sup
      have hcomb : (27 : ℝ) ^ d ≤ (Real.sqrt 216) ^ d * (intMahlerMeasure P) ^ (3 * (d + 1)) :=
        hW_lower.trans hW_upper
      have hsq : ((27 : ℝ) ^ d) ^ 2 ≤
          ((Real.sqrt 216) ^ d * (intMahlerMeasure P) ^ (3 * (d + 1))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcomb 2
      have hlhs_sq : ((27 : ℝ) ^ d) ^ 2 = (216 : ℝ) ^ d * (((3 : ℝ) / 2) ^ d) ^ 3 := by
        have h1 : ((27 : ℝ) ^ d) ^ 2 = ((27 : ℝ) ^ 2) ^ d := by
          rw [← pow_mul, mul_comm d 2, pow_mul]
        have h2 : (216 : ℝ) ^ d * (((3 : ℝ) / 2) ^ d) ^ 3 = (216 * ((3 : ℝ) / 2) ^ 3) ^ d := by
          rw [← pow_mul ((3 : ℝ) / 2), mul_comm d 3, pow_mul ((3 : ℝ) / 2), ← mul_pow]
        rw [h1, h2]
        norm_num
      have hrhs_sq : ((Real.sqrt 216) ^ d * (intMahlerMeasure P) ^ (3 * (d + 1))) ^ 2 =
          (216 : ℝ) ^ d * ((intMahlerMeasure P) ^ (2 * d + 2)) ^ 3 := by
        rw [mul_pow, ← pow_mul (Real.sqrt 216), mul_comm d 2, pow_mul (Real.sqrt 216),
          Real.sq_sqrt (by norm_num), ← pow_mul, ← pow_mul]
        congr 2
        omega
      rw [hlhs_sq, hrhs_sq] at hsq
      have hcube : (((3 : ℝ) / 2) ^ d) ^ 3 ≤ ((intMahlerMeasure P) ^ (2 * d + 2)) ^ 3 :=
        le_of_mul_le_mul_left hsq (by positivity)
      exact le_of_pow_le_pow_left₀ (by decide) (pow_nonneg hP.1.intMahlerMeasure_pos.le _) hcube
  refine ⟨hpow, ?_⟩
  rcases eq_or_lt_of_le hd2 with hdeg2 | hdeg_gt2
  · have hM3 := single_class_2_mod_3_quadratic_floor hP hdeg2.symm
    have hle : ((3 : ℝ) / 2) ^ ((2 : ℝ) / 5) ≤ 3 :=
      (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)).trans (by norm_num)
    exact hle.trans hM3
  · have hd4 : 4 ≤ d := by rcases hP.1.evenDeg with ⟨t, ht⟩; omega
    have hrpow_d := rpow_le_of_pow_le_pow (by norm_num) hP.1.intMahlerMeasure_pos (by omega) hpow
    have hexp : (2 : ℝ) / 5 ≤ (d : ℝ) / ((2 * d + 2 : ℕ) : ℝ) := by
      have hd4R : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans hrpow_d

/-! ## Pure-kernel Bernoulli resultant proofs for `r ≡ 0 (mod m)` and `r ≡ 1 (mod m)` (`m ≥ 2`) -/

/-- **Bernoulli Resultant Bound for `r ≡ 0 (mod m)` (`m ≥ 2`, Jha–Thangadurai Lemma 3.1)**:
Every `P ∈ 𝒫_{m, r}` with `m ∣ r` satisfies `((m^2 + 1) / 4)^d ≤ M(P)^(2d)` and
`Real.sqrt (m^2 + 1) / 2 ≤ M(P)`. -/
theorem single_class_0_bernoulli_mahler_bound {m : ℕ} {r : ℤ} {P : ℤ[X]}
    (hm : 2 ≤ m) (hr : (m : ℤ) ∣ r) (hP : InSingleResidueClass (m : ℤ) r P) :
    (((m : ℝ) ^ 2 + 1) / 4) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (2 * P.natDegree) ∧
      Real.sqrt ((m : ℝ) ^ 2 + 1) / 2 ≤ intMahlerMeasure P := by
  set d : ℕ := P.natDegree
  set N : ℕ := m * m
  have hN1 : 1 ≤ N := by dsimp [N]; nlinarith
  rcases hr with ⟨q₀, hq₀⟩
  obtain ⟨S, hS⟩ := single_residue_class_poly_decomp hP
  set Hp : ℤ[X] := 1 + X ^ d
  set Hm : ℤ[X] := 1 - X ^ d
  set W : ℤ[X] := Hp ^ N * Hm
  have hHp_mod : Hp = C (m : ℤ) * (-(C q₀ * interiorGeomSum d + S)) + P * 1 := by
    have hCr : C r = C (m : ℤ) * C q₀ := by rw [hq₀, map_mul]
    calc
      Hp = C (m : ℤ) * (-(C q₀ * interiorGeomSum d + S)) +
            (X ^ d + C r * interiorGeomSum d + 1 + C (m : ℤ) * S) * 1 := by
            dsimp [Hp]; rw [hCr]; ring
      _ = C (m : ℤ) * (-(C q₀ * interiorGeomSum d + S)) + P * 1 := by rw [← hS]
  have hdeg_Hp : Hp.natDegree ≤ d := (natDegree_add_le _ _).trans (by simp)
  have hdeg_Hm : Hm.natDegree ≤ d := by simpa [Hm] using cyclotomic_binomial_sub_natDegree_le 1 d
  have hdeg_W : W.natDegree ≤ (N + 1) * d := by
    dsimp [W]
    refine natDegree_mul_le.trans ?_
    have hpow : (Hp ^ N).natDegree ≤ N * d :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left N hdeg_Hp)
    calc
      (Hp ^ N).natDegree + Hm.natDegree ≤ N * d + d := Nat.add_le_add hpow hdeg_Hm
      _ = (N + 1) * d := by ring
  have hdeg1_add : (1 : ℤ[X]).natDegree + P.natDegree ≤ d := by rw [natDegree_one, zero_add]
  have hresp_dvd := pow_dvd_resultant_of_mod_mul P Hp 1 (-(C q₀ * interiorGeomSum d + S)) (m : ℤ)
    d hdeg1_add hHp_mod
  have hresp_ne : P.resultant Hp d d ≠ 0 := by
    refine resultant_ne_zero_of_cyclotomic_roots hP.1 hdeg_Hp ?_
    intro z hz
    dsimp [Hp] at hz
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
      eval_add, eval_one, eval_pow, eval_X] at hz
    refine ⟨2 * d, by have := hP.1.twoLeDeg; omega, ?_⟩
    calc
      z ^ (2 * d) = (z ^ d) ^ 2 := by rw [mul_comm, pow_mul]
      _ = ((1 + z ^ d) - 1) ^ 2 := by ring
      _ = 1 := by rw [hz]; norm_num
  have hresm_ne : P.resultant Hm d d ≠ 0 := by
    refine resultant_ne_zero_of_cyclotomic_roots hP.1 hdeg_Hm ?_
    intro z hz
    dsimp [Hm] at hz
    simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
      eval_sub, eval_one, eval_pow, eval_X] at hz
    refine ⟨d, by have := hP.1.twoLeDeg; omega, ?_⟩
    calc
      z ^ d = 1 - (1 - z ^ d) := by ring
      _ = 1 := by rw [hz]; ring
  have hresp_ge := pow_le_abs_resultant_of_dvd (by omega : (0 : ℤ) < (m : ℤ)) hresp_dvd hresp_ne
  have hresm_ge : (1 : ℝ) ≤ |(P.resultant Hm d d : ℝ)| := by
    have : (1 : ℤ) ≤ |P.resultant Hm d d| := Int.one_le_abs hresm_ne
    exact_mod_cast this
  have hresW_eq : |(P.resultant W d ((N + 1) * d) : ℝ)| =
      |(P.resultant Hp d d : ℝ)| ^ N * |(P.resultant Hm d d : ℝ)| := by
    have hC : ((P.resultant W d ((N + 1) * d) : ℤ) : ℂ) =
        ((P.resultant Hp d d : ℤ) : ℂ) ^ N * ((P.resultant Hm d d : ℤ) : ℂ) := by
      rw [complex_resultant_eq_prod_eval_of_monic P W ((N + 1) * d) hP.1.monic hdeg_W,
        complex_resultant_eq_prod_eval_of_monic P Hp d hP.1.monic hdeg_Hp,
        complex_resultant_eq_prod_eval_of_monic P Hm d hP.1.monic hdeg_Hm,
        ← Multiset.prod_map_pow, ← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl fun α _ ↦ ?_
      simp [W, Polynomial.map_mul, Polynomial.map_pow]
    have hZ : P.resultant W d ((N + 1) * d) =
        (P.resultant Hp d d) ^ N * P.resultant Hm d d := by exact_mod_cast hC
    rw [hZ, Int.cast_mul, Int.cast_pow, abs_mul, abs_pow]
  have hW_lower : ((m : ℝ) ^ d) ^ N ≤ |(P.resultant W d ((N + 1) * d) : ℝ)| := by
    rw [hresW_eq]
    calc
      ((m : ℝ) ^ d) ^ N = ((m : ℝ) ^ d) ^ N * 1 := by ring
      _ ≤ |(P.resultant Hp d d : ℝ)| ^ N * |(P.resultant Hm d d : ℝ)| :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hresp_ge N) hresm_ge zero_le_one
          (pow_nonneg (abs_nonneg _) N)
  set Bsq : ℝ := 4 ^ (N + 1) * (N : ℝ) ^ N / ((N : ℝ) + 1) ^ (N + 1)
  have hBsq_nn : 0 ≤ Bsq := by dsimp [Bsq]; positivity
  have hW_sup : ∀ z : ℂ, ‖z‖ = 1 → ‖(W.map (Int.castRingHom ℂ)).eval z‖ ≤ Real.sqrt Bsq := by
    intro z hz
    have hu : ‖z ^ d‖ = 1 := by rw [norm_pow, hz, one_pow]
    have hev : (W.map (Int.castRingHom ℂ)).eval z = (1 + z ^ d) ^ N * (1 - z ^ d) := by
      dsimp [W, Hp, Hm]; simp
    rw [hev, Real.le_sqrt (norm_nonneg _) hBsq_nn]
    exact single_weighted_binomial_norm_sq_le hN1 hu
  have hW_upper := abs_resultant_le_sup_pow_mul_intMahlerMeasure_pow P W ((N + 1) * d)
    hP.1.monic hdeg_W (Real.sqrt_nonneg _) hW_sup
  have hsq : (((m : ℝ) ^ d) ^ N) ^ 2 ≤
      ((Real.sqrt Bsq) ^ d * (intMahlerMeasure P) ^ ((N + 1) * d)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hW_lower.trans hW_upper) 2
  have hNR : (N : ℝ) = (m : ℝ) ^ 2 := by dsimp [N]; push_cast; ring
  have hlhs_sq : (((m : ℝ) ^ d) ^ N) ^ 2 = ((N : ℝ) ^ N) ^ d := by
    calc
      (((m : ℝ) ^ d) ^ N) ^ 2 = (((m : ℝ) ^ 2) ^ N) ^ d := by
        simp only [← pow_mul]; congr 1; ring
      _ = ((N : ℝ) ^ N) ^ d := by rw [← hNR]
  have hrhs_sq : ((Real.sqrt Bsq) ^ d * (intMahlerMeasure P) ^ ((N + 1) * d)) ^ 2 =
      Bsq ^ d * ((intMahlerMeasure P) ^ (2 * d)) ^ (N + 1) := by
    rw [mul_pow, ← pow_mul (Real.sqrt Bsq), mul_comm d 2, pow_mul (Real.sqrt Bsq),
      Real.sq_sqrt hBsq_nn, ← pow_mul, ← pow_mul]
    congr 2; ring
  rw [hlhs_sq, hrhs_sq] at hsq
  have hNN_pos : (0 : ℝ) < ((N : ℝ) ^ N) ^ d := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    positivity
  have hN1_pos : (0 : ℝ) < (((N : ℝ) + 1) ^ (N + 1)) ^ d := by positivity
  have hmul_den := mul_le_mul_of_nonneg_left hsq hN1_pos.le
  have hclear : (((N : ℝ) + 1) ^ (N + 1)) ^ d *
      (Bsq ^ d * ((intMahlerMeasure P) ^ (2 * d)) ^ (N + 1)) =
      ((N : ℝ) ^ N) ^ d * ((4 ^ (N + 1)) ^ d * ((intMahlerMeasure P) ^ (2 * d)) ^ (N + 1)) := by
    dsimp [Bsq]
    rw [div_pow, ← mul_assoc, mul_div_cancel₀ _ hN1_pos.ne', mul_pow]
    ring
  rw [hclear, mul_comm ((((N : ℝ) + 1) ^ (N + 1)) ^ d)] at hmul_den
  have hcancelled : (((N : ℝ) + 1) ^ (N + 1)) ^ d ≤
      (4 ^ (N + 1)) ^ d * ((intMahlerMeasure P) ^ (2 * d)) ^ (N + 1) :=
    le_of_mul_le_mul_left hmul_den hNN_pos
  have hpow_N1 : ((((m : ℝ) ^ 2 + 1) / 4) ^ d) ^ (N + 1) ≤
      ((intMahlerMeasure P) ^ (2 * d)) ^ (N + 1) := by
    rw [← hNR, ← pow_mul, mul_comm d (N + 1), div_pow, pow_mul (4 : ℝ) (N + 1) d,
      div_le_iff₀ (by positivity), pow_mul ((N : ℝ) + 1) (N + 1) d, mul_comm]
    exact hcancelled
  have hpow_main : (((m : ℝ) ^ 2 + 1) / 4) ^ d ≤ (intMahlerMeasure P) ^ (2 * d) :=
    le_of_pow_le_pow_left₀ (by omega) (pow_nonneg hP.1.intMahlerMeasure_pos.le _) hpow_N1
  refine ⟨hpow_main, ?_⟩
  have hsq_root : (Real.sqrt ((m : ℝ) ^ 2 + 1) / 2) ^ (2 * d) ≤ (intMahlerMeasure P) ^ (2 * d) := by
    have hlhs : (Real.sqrt ((m : ℝ) ^ 2 + 1) / 2) ^ (2 * d) = (((m : ℝ) ^ 2 + 1) / 4) ^ d := by
      rw [pow_mul, div_pow, Real.sq_sqrt (by positivity)]
      norm_num
    rw [hlhs]
    exact hpow_main
  exact le_of_pow_le_pow_left₀ (by have := hP.1.twoLeDeg; omega) hP.1.intMahlerMeasure_pos.le hsq_root

/-- **Self-Contained BDM Bernoulli Resultant Bound for `r ≡ 1 (mod m)` (`m ≥ 2`)**:
Re-proves the Borwein–Dobrowolski–Mossinghoff degree-wise bound
`((m^2 + 1) / 4)^d ≤ M(P)^(2 * (d + 1))` (restated for `m ≥ 3` in Jha–Thangadurai Theorem 2.4 as
`log M(P) ≥ (d / (d + 1)) log(√(m^2 + 1) / 2)`) and combines `d ≥ 4` (`d / (d + 1) ≥ 4 / 5`) with
`d = 2` quadratic elimination (`M(P) ≥ 2`) to supply the uniform `(Real.sqrt (m^2 + 1) / 2)^(4 / 5)`
branch of `biluFreeSingleClassConstant`. -/
theorem single_class_1_bernoulli_mahler_bound {m : ℕ} {r : ℤ} {P : ℤ[X]}
    (hm : 2 ≤ m) (hr : (m : ℤ) ∣ (r - 1)) (hP : InSingleResidueClass (m : ℤ) r P) :
    (((m : ℝ) ^ 2 + 1) / 4) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (2 * (P.natDegree + 1)) ∧
      (Real.sqrt ((m : ℝ) ^ 2 + 1) / 2) ^ ((4 : ℝ) / 5) ≤ intMahlerMeasure P := by
  set d : ℕ := P.natDegree
  set N : ℕ := m * m
  have hN1 : 1 ≤ N := by dsimp [N]; nlinarith
  rcases hr with ⟨q₁, hq₁⟩
  obtain ⟨Q₀, hQ₀⟩ := single_class_general_telescoping_mod hP
  set Hm : ℤ[X] := 1 - X ^ (d + 1)
  set Hp : ℤ[X] := 1 + X ^ (d + 1)
  set W : ℤ[X] := Hm ^ N * Hp
  have hHm_mod : Hm = C (m : ℤ) * (Q₀ - C q₁ * (X - X ^ d)) + P * (1 - X) := by
    have hCr1 : C (r - 1) = C (m : ℤ) * C q₁ := by rw [hq₁, map_mul]
    calc
      Hm = ((1 + C (r - 1) * X) - X ^ d * (C (r - 1) + X)) -
            C (m : ℤ) * (C q₁ * (X - X ^ d)) := by
            dsimp [Hm]; rw [pow_succ, hCr1]; ring
      _ = (C (m : ℤ) * Q₀ + P * (1 - X)) - C (m : ℤ) * (C q₁ * (X - X ^ d)) := by rw [hQ₀]
      _ = C (m : ℤ) * (Q₀ - C q₁ * (X - X ^ d)) + P * (1 - X) := by ring
  have hdeg_Hm : Hm.natDegree ≤ d + 1 := by
    simpa [Hm] using cyclotomic_binomial_sub_natDegree_le 1 (d + 1)
  have hdeg_Hp : Hp.natDegree ≤ d + 1 := (natDegree_add_le _ _).trans (by simp)
  have hdeg_W : W.natDegree ≤ (N + 1) * (d + 1) := by
    dsimp [W]
    refine natDegree_mul_le.trans ?_
    have hpow : (Hm ^ N).natDegree ≤ N * (d + 1) :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left N hdeg_Hm)
    calc
      (Hm ^ N).natDegree + Hp.natDegree ≤ N * (d + 1) + (d + 1) := Nat.add_le_add hpow hdeg_Hp
      _ = (N + 1) * (d + 1) := by ring
  have h1mX : (1 - X : ℤ[X]).natDegree + P.natDegree ≤ d + 1 := by
    have hle1 : (1 - X : ℤ[X]).natDegree ≤ 1 := by
      simpa using cyclotomic_binomial_sub_natDegree_le 1 1
    omega
  have hresm_dvd := pow_dvd_resultant_of_mod_mul P Hm (1 - X) (Q₀ - C q₁ * (X - X ^ d)) (m : ℤ)
    (d + 1) h1mX hHm_mod
  have hresm_ne : P.resultant Hm d (d + 1) ≠ 0 := by
    refine resultant_ne_zero_of_cyclotomic_roots hP.1 hdeg_Hm ?_
    intro z hz
    dsimp [Hm] at hz
    simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
      eval_sub, eval_one, eval_pow, eval_X] at hz
    refine ⟨d + 1, by omega, ?_⟩
    calc
      z ^ (d + 1) = 1 - (1 - z ^ (d + 1)) := by ring
      _ = 1 := by rw [hz]; ring
  have hresp_ne : P.resultant Hp d (d + 1) ≠ 0 := by
    refine resultant_ne_zero_of_cyclotomic_roots hP.1 hdeg_Hp ?_
    intro z hz
    dsimp [Hp] at hz
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
      eval_add, eval_one, eval_pow, eval_X] at hz
    refine ⟨2 * (d + 1), by omega, ?_⟩
    calc
      z ^ (2 * (d + 1)) = (z ^ (d + 1)) ^ 2 := by rw [mul_comm, pow_mul]
      _ = ((1 + z ^ (d + 1)) - 1) ^ 2 := by ring
      _ = 1 := by rw [hz]; norm_num
  have hresm_ge := pow_le_abs_resultant_of_dvd (by omega : (0 : ℤ) < (m : ℤ)) hresm_dvd hresm_ne
  have hresp_ge : (1 : ℝ) ≤ |(P.resultant Hp d (d + 1) : ℝ)| := by
    have : (1 : ℤ) ≤ |P.resultant Hp d (d + 1)| := Int.one_le_abs hresp_ne
    exact_mod_cast this
  have hresW_eq : |(P.resultant W d ((N + 1) * (d + 1)) : ℝ)| =
      |(P.resultant Hm d (d + 1) : ℝ)| ^ N * |(P.resultant Hp d (d + 1) : ℝ)| := by
    have hC : ((P.resultant W d ((N + 1) * (d + 1)) : ℤ) : ℂ) =
        ((P.resultant Hm d (d + 1) : ℤ) : ℂ) ^ N * ((P.resultant Hp d (d + 1) : ℤ) : ℂ) := by
      rw [complex_resultant_eq_prod_eval_of_monic P W ((N + 1) * (d + 1)) hP.1.monic hdeg_W,
        complex_resultant_eq_prod_eval_of_monic P Hm (d + 1) hP.1.monic hdeg_Hm,
        complex_resultant_eq_prod_eval_of_monic P Hp (d + 1) hP.1.monic hdeg_Hp,
        ← Multiset.prod_map_pow, ← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl fun α _ ↦ ?_
      simp [W, Polynomial.map_mul, Polynomial.map_pow]
    have hZ : P.resultant W d ((N + 1) * (d + 1)) =
        (P.resultant Hm d (d + 1)) ^ N * P.resultant Hp d (d + 1) := by exact_mod_cast hC
    rw [hZ, Int.cast_mul, Int.cast_pow, abs_mul, abs_pow]
  have hW_lower : ((m : ℝ) ^ d) ^ N ≤ |(P.resultant W d ((N + 1) * (d + 1)) : ℝ)| := by
    rw [hresW_eq]
    calc
      ((m : ℝ) ^ d) ^ N = ((m : ℝ) ^ d) ^ N * 1 := by ring
      _ ≤ |(P.resultant Hm d (d + 1) : ℝ)| ^ N * |(P.resultant Hp d (d + 1) : ℝ)| :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hresm_ge N) hresp_ge zero_le_one
          (pow_nonneg (abs_nonneg _) N)
  set Bsq : ℝ := 4 ^ (N + 1) * (N : ℝ) ^ N / ((N : ℝ) + 1) ^ (N + 1)
  have hBsq_nn : 0 ≤ Bsq := by dsimp [Bsq]; positivity
  have hW_sup : ∀ z : ℂ, ‖z‖ = 1 → ‖(W.map (Int.castRingHom ℂ)).eval z‖ ≤ Real.sqrt Bsq := by
    intro z hz
    have hu : ‖-(z ^ (d + 1))‖ = 1 := by rw [norm_neg, norm_pow, hz, one_pow]
    have hev : (W.map (Int.castRingHom ℂ)).eval z =
        (1 + -(z ^ (d + 1))) ^ N * (1 - -(z ^ (d + 1))) := by
      dsimp [W, Hm, Hp]; simp [sub_eq_add_neg]
    rw [hev, Real.le_sqrt (norm_nonneg _) hBsq_nn]
    exact single_weighted_binomial_norm_sq_le hN1 hu
  have hW_upper := abs_resultant_le_sup_pow_mul_intMahlerMeasure_pow P W ((N + 1) * (d + 1))
    hP.1.monic hdeg_W (Real.sqrt_nonneg _) hW_sup
  have hsq : (((m : ℝ) ^ d) ^ N) ^ 2 ≤
      ((Real.sqrt Bsq) ^ d * (intMahlerMeasure P) ^ ((N + 1) * (d + 1))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hW_lower.trans hW_upper) 2
  have hNR : (N : ℝ) = (m : ℝ) ^ 2 := by dsimp [N]; push_cast; ring
  have hlhs_sq : (((m : ℝ) ^ d) ^ N) ^ 2 = ((N : ℝ) ^ N) ^ d := by
    calc
      (((m : ℝ) ^ d) ^ N) ^ 2 = (((m : ℝ) ^ 2) ^ N) ^ d := by
        simp only [← pow_mul]; congr 1; ring
      _ = ((N : ℝ) ^ N) ^ d := by rw [← hNR]
  have hrhs_sq : ((Real.sqrt Bsq) ^ d * (intMahlerMeasure P) ^ ((N + 1) * (d + 1))) ^ 2 =
      Bsq ^ d * ((intMahlerMeasure P) ^ (2 * (d + 1))) ^ (N + 1) := by
    rw [mul_pow, ← pow_mul (Real.sqrt Bsq), mul_comm d 2, pow_mul (Real.sqrt Bsq),
      Real.sq_sqrt hBsq_nn, ← pow_mul, ← pow_mul]
    congr 2; ring
  rw [hlhs_sq, hrhs_sq] at hsq
  have hNN_pos : (0 : ℝ) < ((N : ℝ) ^ N) ^ d := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    positivity
  have hN1_pos : (0 : ℝ) < (((N : ℝ) + 1) ^ (N + 1)) ^ d := by positivity
  have hmul_den := mul_le_mul_of_nonneg_left hsq hN1_pos.le
  have hclear : (((N : ℝ) + 1) ^ (N + 1)) ^ d *
      (Bsq ^ d * ((intMahlerMeasure P) ^ (2 * (d + 1))) ^ (N + 1)) =
      ((N : ℝ) ^ N) ^ d * ((4 ^ (N + 1)) ^ d * ((intMahlerMeasure P) ^ (2 * (d + 1))) ^ (N + 1)) := by
    dsimp [Bsq]
    rw [div_pow, ← mul_assoc, mul_div_cancel₀ _ hN1_pos.ne', mul_pow]
    ring
  rw [hclear, mul_comm ((((N : ℝ) + 1) ^ (N + 1)) ^ d)] at hmul_den
  have hcancelled : (((N : ℝ) + 1) ^ (N + 1)) ^ d ≤
      (4 ^ (N + 1)) ^ d * ((intMahlerMeasure P) ^ (2 * (d + 1))) ^ (N + 1) :=
    le_of_mul_le_mul_left hmul_den hNN_pos
  have hpow_N1 : ((((m : ℝ) ^ 2 + 1) / 4) ^ d) ^ (N + 1) ≤
      ((intMahlerMeasure P) ^ (2 * (d + 1))) ^ (N + 1) := by
    rw [← hNR, ← pow_mul, mul_comm d (N + 1), div_pow, pow_mul (4 : ℝ) (N + 1) d,
      div_le_iff₀ (by positivity), pow_mul ((N : ℝ) + 1) (N + 1) d, mul_comm]
    exact hcancelled
  have hpow_main : (((m : ℝ) ^ 2 + 1) / 4) ^ d ≤ (intMahlerMeasure P) ^ (2 * (d + 1)) :=
    le_of_pow_le_pow_left₀ (by omega) (pow_nonneg hP.1.intMahlerMeasure_pos.le _) hpow_N1
  refine ⟨hpow_main, ?_⟩
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hbase_ge1 : (1 : ℝ) ≤ Real.sqrt ((m : ℝ) ^ 2 + 1) / 2 := by
    rw [one_le_div (by norm_num)]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rcases eq_or_lt_of_le hP.1.twoLeDeg with hdeg2 | hdeg_gt2
  · obtain ⟨habs3, hquad⟩ := quadratic_lehmerCandidate_mahlerMeasure_ge hP.1 hdeg2.symm
    by_cases hm4 : m ≤ 4
    · have hm4R : (m : ℝ) ≤ 4 := by exact_mod_cast hm4
      have hM2 : (2 : ℝ) ≤ intMahlerMeasure P := by
        have : (3 : ℝ) ≤ |(P.coeff 1 : ℝ)| := by exact_mod_cast habs3
        linarith
      have hle2 : (Real.sqrt ((m : ℝ) ^ 2 + 1) / 2) ^ ((4 : ℝ) / 5) ≤ 2 := by
        have hsqrt_le : Real.sqrt ((m : ℝ) ^ 2 + 1) / 2 ≤ Real.sqrt 17 / 2 := by
          gcongr; nlinarith
        have h17_le : (Real.sqrt 17 / 2) ^ ((4 : ℝ) / 5) ≤ 2 := by
          have hp5 : ((Real.sqrt 17 / 2) ^ ((4 : ℝ) / 5)) ^ 5 ≤ (2 : ℝ) ^ 5 := by
            rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by positivity)]
            have h4 : (4 : ℝ) / 5 * (5 : ℕ) = (4 : ℕ) := by norm_num
            rw [h4, Real.rpow_natCast, div_pow]
            have hsq4 : (Real.sqrt 17) ^ 4 = 289 := by
              have : (Real.sqrt 17) ^ 4 = ((Real.sqrt 17) ^ 2) ^ 2 := by ring
              rw [this, Real.sq_sqrt (by norm_num)]
              norm_num
            rw [hsq4]
            norm_num
          exact le_of_pow_le_pow_left₀ (by decide) (by norm_num) hp5
        exact (Real.rpow_le_rpow (by positivity) hsqrt_le (by positivity)).trans h17_le
      exact hle2.trans hM2
    · have hm5 : 5 ≤ m := by omega
      have hm5R : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
      rcases hP.2 1 le_rfl (by omega) with ⟨k, hk⟩
      have habs_m1 : (m : ℤ) - 1 ≤ |P.coeff 1| := by
        have hc1 : P.coeff 1 = 1 + (m : ℤ) * (q₁ + k) := by linarith
        have hqk_ne0 : q₁ + k ≠ 0 := by
          intro h0; rw [h0, mul_zero, add_zero] at hc1; rw [hc1] at habs3; norm_num at habs3
        rw [hc1]
        rcases lt_trichotomy (q₁ + k) 0 with hlt | h0 | hgt
        · have hle : (m : ℤ) * (q₁ + k) ≤ -(m : ℤ) := by
            have : 1 ≤ -(q₁ + k) := by omega
            have := le_mul_of_one_le_right (by omega : (0 : ℤ) ≤ (m : ℤ)) this
            linarith
          rw [abs_of_nonpos (by omega)]; omega
        · exact (hqk_ne0 h0).elim
        · have hge : (m : ℤ) ≤ (m : ℤ) * (q₁ + k) :=
            le_mul_of_one_le_right (by omega : (0 : ℤ) ≤ (m : ℤ)) (by omega)
          rw [abs_of_nonneg (by omega)]; omega
      have hMm2 : (m : ℝ) - 2 ≤ intMahlerMeasure P := by
        have : (m : ℝ) - 1 ≤ |(P.coeff 1 : ℝ)| := by
          have hZ : (((m : ℤ) - 1 : ℤ) : ℝ) ≤ ((|P.coeff 1| : ℤ) : ℝ) := by exact_mod_cast habs_m1
          simpa using hZ
        linarith
      have hsqrt_le_m2 : Real.sqrt ((m : ℝ) ^ 2 + 1) / 2 ≤ (m : ℝ) - 2 := by
        rw [div_le_iff₀ (by norm_num), ← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ ((m : ℝ) - 2) * 2)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hrpow_le := Real.rpow_le_self_of_one_le hbase_ge1 (by norm_num : (4 : ℝ) / 5 ≤ 1)
      exact (hrpow_le.trans hsqrt_le_m2).trans hMm2
  · have hd4 : 4 ≤ d := by rcases hP.1.evenDeg with ⟨t, ht⟩; omega
    have hpow_sqrt : (Real.sqrt ((m : ℝ) ^ 2 + 1) / 2) ^ (2 * d) ≤
        (intMahlerMeasure P) ^ (2 * (d + 1)) := by
      have hlhs : (Real.sqrt ((m : ℝ) ^ 2 + 1) / 2) ^ (2 * d) = (((m : ℝ) ^ 2 + 1) / 4) ^ d := by
        rw [pow_mul, div_pow, Real.sq_sqrt (by positivity)]; norm_num
      rw [hlhs]; exact hpow_main
    have hrpow_d := rpow_le_of_pow_le_pow hbase_ge1 hP.1.intMahlerMeasure_pos (by omega) hpow_sqrt
    have hexp : (4 : ℝ) / 5 ≤ ((2 * d : ℕ) : ℝ) / ((2 * (d + 1) : ℕ) : ℝ) := by
      have hd4R : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
      push_cast
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp).trans hrpow_d

/-! ## Self-contained modulus-`5` (`δ = 2`) paired-lift helper and interior `m ≥ 2δ + 3` lift -/

/-- **Self-Contained Modulus-`5` Paired-Lift Helper (`r ≡ 3` or `r ≡ 4 (mod 5)`)**:
Self-contained paired-lift helper for `biluFreeSingleClassConstant` at `m = 5, δ = 2`, proving
`2^d ≤ M(P)^(2d + 2)` (matching the `d ≥ 6` degree-wise inequality of Jha–Thangadurai Theorems 5.1
and 6.1) and the uniform `d ≥ 2` bound `2^(2 / 5) ≤ M(P)` (`≈ 1.319508`; note that Jha–Thangadurai
Theorems 1.2, 5.1, and 6.1 establish the stronger uniform constant `2^(3 / 7) ≈ 1.345900` via a
dedicated `d = 4` analysis). -/
theorem single_class_mod_5_paired_bound {r : ℤ} {P : ℤ[X]}
    (hdelta : singleClassDelta 5 r = 2) (hP : InSingleResidueClass 5 r P) :
    (2 : ℝ) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (2 * P.natDegree + 2) ∧
      (2 : ℝ) ^ ((2 : ℝ) / 5) ≤ intMahlerMeasure P := by
  set d : ℕ := P.natDegree
  set c : ℤ := singleClassCenteredShift 5 r
  have hc_abs : |c| = 2 := by
    have := Int.natCast_natAbs c
    change (singleClassDelta 5 r : ℤ) = |c| at this
    omega
  obtain ⟨_, _, _, hcdvd⟩ := exists_shift_eq_singleClassDelta (by decide : 1 ≤ 5) r
  have hpow : (2 : ℝ) ^ d ≤ (intMahlerMeasure P) ^ (2 * d + 2) := by
    rcases eq_or_lt_of_le hP.1.twoLeDeg with hdeg2 | hdeg_gt2
    · obtain ⟨habs3, hquad⟩ := quadratic_lehmerCandidate_mahlerMeasure_ge hP.1 hdeg2.symm
      have hM2 : (2 : ℝ) ≤ intMahlerMeasure P := by
        have : (3 : ℝ) ≤ |(P.coeff 1 : ℝ)| := by exact_mod_cast habs3
        linarith
      change (2 : ℝ) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (2 * P.natDegree + 2)
      rw [← hdeg2]
      calc
        (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * 2 + 2) := by norm_num
        _ ≤ (intMahlerMeasure P) ^ (2 * 2 + 2) := pow_le_pow_left₀ (by norm_num) hM2 _
    · have hd4 : 4 ≤ d := by rcases hP.1.evenDeg with ⟨t, ht⟩; omega
      rcases eq_or_eq_neg_of_abs_eq hc_abs with hc2 | hc_neg2
      · have hP3 : InSingleResidueClass 5 3 P := by
          refine ⟨hP.1, fun j hj1 hjd ↦ ?_⟩
          rcases hP.2 j hj1 hjd with ⟨k₁, hk₁⟩
          rcases hcdvd with ⟨k₂, hk₂⟩
          change r - 1 - c = 5 * k₂ at hk₂
          exact ⟨k₁ + k₂, by omega⟩
        set A : ℤ[X] := (1 + C 2 * X) - X ^ d * (C 2 + X)
        set B : ℤ[X] := (C 2 - X) + X ^ d * (1 - C 2 * X)
        by_cases hresA0 : P.resultant A d (d + 1) = 0
        · have hM2 := mahlerMeasure_ge_2_of_resultant_first_lift_3_eq_zero hP.1 hresA0
          calc
            (2 : ℝ) ^ d ≤ ((2 : ℝ) ^ 2) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
            _ = (2 : ℝ) ^ (2 * d) * 1 := by rw [← pow_mul]; ring
            _ ≤ (2 : ℝ) ^ (2 * d) * (2 : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
            _ = (2 : ℝ) ^ (2 * d + 2) := by rw [← pow_add]
            _ ≤ (intMahlerMeasure P) ^ (2 * d + 2) := pow_le_pow_left₀ (by norm_num) hM2 _
        · obtain ⟨QA, hQA⟩ := single_class_general_telescoping_mod hP3
          have h31 : ((3 : ℤ) - 1) = 2 := by norm_num
          rw [h31] at hQA
          have hA_eq : A = C 5 * QA + P * (1 - X) := hQA
          have hQB : B = C 5 * (C 2 * QA + (X ^ d - X)) + P * (C 2 * (1 - X)) := by
            calc
              B = C 2 * A + C 5 * (X ^ d - X) := by dsimp [A, B]; simp only [map_ofNat]; ring
              _ = C 2 * (C 5 * QA + P * (1 - X)) + C 5 * (X ^ d - X) := by rw [hA_eq]
              _ = C 5 * (C 2 * QA + (X ^ d - X)) + P * (C 2 * (1 - X)) := by ring
          have hAdeg : A.natDegree ≤ d + 1 := by
            have hexp : A = C 1 + C 2 * X + C (-2) * X ^ d + C (-1) * X ^ (d + 1) := by
              dsimp [A]; rw [pow_succ]; simp [sub_eq_add_neg]; ring
            rw [hexp]; exact four_term_lift_natDegree_le 1 2 (-2) (-1) (by omega)
          have hBdeg : B.natDegree ≤ d + 1 := doubled_lift_pos_deg_le hP.1.twoLeDeg
          have h1mX : (1 - X : ℤ[X]).natDegree + P.natDegree ≤ d + 1 := by
            have hle1 : (1 - X : ℤ[X]).natDegree ≤ 1 := by
              simpa using cyclotomic_binomial_sub_natDegree_le 1 1
            omega
          have h21mX : (C (2 : ℤ) * (1 - X) : ℤ[X]).natDegree + P.natDegree ≤ d + 1 := by
            have hle1 : (C (2 : ℤ) * (1 - X) : ℤ[X]).natDegree ≤ 1 :=
              (natDegree_C_mul_le _ _).trans (by simpa using cyclotomic_binomial_sub_natDegree_le 1 1)
            omega
          have hA_ge := pow_le_abs_resultant_of_dvd (by norm_num)
            (pow_dvd_resultant_of_mod_mul P A (1 - X) QA 5 (d + 1) h1mX hA_eq) hresA0
          have hB_ge := pow_le_abs_resultant_of_dvd (by norm_num)
            (pow_dvd_resultant_of_mod_mul P B (C 2 * (1 - X)) (C 2 * QA + (X ^ d - X)) 5 (d + 1)
              h21mX hQB)
            (resultant_second_lift_3_ne_zero hP.1 (s := 2) (by decide))
          have hsup : ∀ z : ℂ, ‖z‖ = 1 →
              ‖(A.map (Int.castRingHom ℂ)).eval z * (B.map (Int.castRingHom ℂ)).eval z‖ ≤
                (25 : ℝ) / 2 := by
            intro z hz
            have hw : ‖z ^ d‖ = 1 := by rw [norm_pow, hz, one_pow]
            have hev : (A.map (Int.castRingHom ℂ)).eval z * (B.map (Int.castRingHom ℂ)).eval z =
                ((1 + 2 * z) - z ^ d * (2 + z)) * ((2 - z) + z ^ d * (1 - 2 * z)) := by
              dsimp [A, B]; simp
            rw [hev]
            exact paired_lift_mod_5_torus_sup_bound hz hw
          have hmul := abs_mul_resultant_le_sup_pow_mul_intMahlerMeasure_pow P A B (d + 1) (d + 1)
            hP.1.monic hAdeg hBdeg (by norm_num) hsup
          have h25 : (((25 : ℝ) / 2) ^ d) * (2 : ℝ) ^ d ≤
              (((25 : ℝ) / 2) ^ d) * (intMahlerMeasure P) ^ (2 * d + 2) := by
            calc
              (((25 : ℝ) / 2) ^ d) * (2 : ℝ) ^ d = (5 : ℝ) ^ d * (5 : ℝ) ^ d := by
                rw [← mul_pow, ← mul_pow]; norm_num
              _ ≤ |(P.resultant A d (d + 1) : ℝ)| * |(P.resultant B d (d + 1) : ℝ)| :=
                mul_le_mul hA_ge hB_ge (by positivity) (abs_nonneg _)
              _ ≤ ((25 : ℝ) / 2) ^ d * (intMahlerMeasure P) ^ ((d + 1) + (d + 1)) := hmul
              _ = ((25 : ℝ) / 2) ^ d * (intMahlerMeasure P) ^ (2 * d + 2) := by congr 2; omega
          exact le_of_mul_le_mul_left h25 (by positivity)
      · have hP4 : InSingleResidueClass 5 4 P := by
          refine ⟨hP.1, fun j hj1 hjd ↦ ?_⟩
          rcases hP.2 j hj1 hjd with ⟨k₁, hk₁⟩
          rcases hcdvd with ⟨k₂, hk₂⟩
          change r - 1 - c = 5 * k₂ at hk₂
          exact ⟨k₁ + k₂ - 1, by omega⟩
        set Cpoly : ℤ[X] := (1 - C 2 * X) + X ^ d * (C 2 - X)
        set Dpoly : ℤ[X] := (C 2 + X) - X ^ d * (1 + C 2 * X)
        by_cases hresC0 : P.resultant Cpoly d (d + 1) = 0
        · have hM17 := mahlerMeasure_ge_17_div_10_of_resultant_first_lift_neg1_eq_zero hP.1 hd4
            hresC0
          calc
            (2 : ℝ) ^ d ≤ (((17 : ℝ) / 10) ^ 2) ^ d :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) d
            _ = ((17 : ℝ) / 10) ^ (2 * d) * 1 := by rw [← pow_mul]; ring
            _ ≤ ((17 : ℝ) / 10) ^ (2 * d) * ((17 : ℝ) / 10) ^ 2 :=
              mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
            _ = ((17 : ℝ) / 10) ^ (2 * d + 2) := by rw [← pow_add]
            _ ≤ (intMahlerMeasure P) ^ (2 * d + 2) := pow_le_pow_left₀ (by norm_num) hM17 _
        · obtain ⟨Q₀, hQ₀⟩ := single_class_general_telescoping_mod hP4
          have h41 : ((4 : ℤ) - 1) = 3 := by norm_num
          rw [h41] at hQ₀
          have hQC : Cpoly = C 5 * (Q₀ + (X ^ d - X)) + P * (1 - X) := by
            calc
              Cpoly = ((1 + C 3 * X) - X ^ d * (C 3 + X)) + C 5 * (X ^ d - X) := by
                dsimp [Cpoly]; simp only [map_ofNat]; ring
              _ = (C 5 * Q₀ + P * (1 - X)) + C 5 * (X ^ d - X) := by rw [hQ₀]
              _ = C 5 * (Q₀ + (X ^ d - X)) + P * (1 - X) := by ring
          have hQD : Dpoly = C 5 * (C 2 * Q₀ + (X ^ d - X)) + P * (C 2 * (1 - X)) := by
            calc
              Dpoly = C 2 * ((1 + C 3 * X) - X ^ d * (C 3 + X)) + C 5 * (X ^ d - X) := by
                dsimp [Dpoly]; simp only [map_ofNat]; ring
              _ = C 2 * (C 5 * Q₀ + P * (1 - X)) + C 5 * (X ^ d - X) := by rw [hQ₀]
              _ = C 5 * (C 2 * Q₀ + (X ^ d - X)) + P * (C 2 * (1 - X)) := by ring
          have hCdeg : Cpoly.natDegree ≤ d + 1 := by
            have hexp : Cpoly = C 1 + C (-2) * X + C 2 * X ^ d + C (-1) * X ^ (d + 1) := by
              dsimp [Cpoly]; rw [pow_succ]; simp [sub_eq_add_neg]; ring
            rw [hexp]; exact four_term_lift_natDegree_le 1 (-2) 2 (-1) (by omega)
          have hDdeg : Dpoly.natDegree ≤ d + 1 := doubled_lift_neg_deg_le hP.1.twoLeDeg
          have h1mX : (1 - X : ℤ[X]).natDegree + P.natDegree ≤ d + 1 := by
            have hle1 : (1 - X : ℤ[X]).natDegree ≤ 1 := by
              simpa using cyclotomic_binomial_sub_natDegree_le 1 1
            omega
          have h21mX : (C (2 : ℤ) * (1 - X) : ℤ[X]).natDegree + P.natDegree ≤ d + 1 := by
            have hle1 : (C (2 : ℤ) * (1 - X) : ℤ[X]).natDegree ≤ 1 :=
              (natDegree_C_mul_le _ _).trans (by simpa using cyclotomic_binomial_sub_natDegree_le 1 1)
            omega
          have hC_ge := pow_le_abs_resultant_of_dvd (by norm_num)
            (pow_dvd_resultant_of_mod_mul P Cpoly (1 - X) (Q₀ + (X ^ d - X)) 5 (d + 1) h1mX hQC)
            hresC0
          have hD_ge := pow_le_abs_resultant_of_dvd (by norm_num)
            (pow_dvd_resultant_of_mod_mul P Dpoly (C 2 * (1 - X)) (C 2 * Q₀ + (X ^ d - X)) 5 (d + 1)
              h21mX hQD)
            (resultant_second_lift_neg1_ne_zero hP.1 (s := 2) (by decide))
          have hsup : ∀ z : ℂ, ‖z‖ = 1 →
              ‖(Cpoly.map (Int.castRingHom ℂ)).eval z *
                (Dpoly.map (Int.castRingHom ℂ)).eval z‖ ≤ (25 : ℝ) / 2 := by
            intro z hz
            have hnz : ‖-z‖ = 1 := by simp [hz]
            have hnw : ‖-(z ^ d)‖ = 1 := by rw [norm_neg, norm_pow, hz, one_pow]
            have hb := paired_lift_mod_5_torus_sup_bound hnz hnw
            have hev : (Cpoly.map (Int.castRingHom ℂ)).eval z *
                (Dpoly.map (Int.castRingHom ℂ)).eval z =
                ((1 + 2 * (-z)) - (-(z ^ d)) * (2 + (-z))) *
                  ((2 - (-z)) + (-(z ^ d)) * (1 - 2 * (-z))) := by
              dsimp [Cpoly, Dpoly]; simp; ring
            rw [hev]; exact hb
          have hmul := abs_mul_resultant_le_sup_pow_mul_intMahlerMeasure_pow P Cpoly Dpoly
            (d + 1) (d + 1) hP.1.monic hCdeg hDdeg (by norm_num) hsup
          have h25 : (((25 : ℝ) / 2) ^ d) * (2 : ℝ) ^ d ≤
              (((25 : ℝ) / 2) ^ d) * (intMahlerMeasure P) ^ (2 * d + 2) := by
            calc
              (((25 : ℝ) / 2) ^ d) * (2 : ℝ) ^ d = (5 : ℝ) ^ d * (5 : ℝ) ^ d := by
                rw [← mul_pow, ← mul_pow]; norm_num
              _ ≤ |(P.resultant Cpoly d (d + 1) : ℝ)| * |(P.resultant Dpoly d (d + 1) : ℝ)| :=
                mul_le_mul hC_ge hD_ge (by positivity) (abs_nonneg _)
              _ ≤ ((25 : ℝ) / 2) ^ d * (intMahlerMeasure P) ^ ((d + 1) + (d + 1)) := hmul
              _ = ((25 : ℝ) / 2) ^ d * (intMahlerMeasure P) ^ (2 * d + 2) := by congr 2; omega
          exact le_of_mul_le_mul_left h25 (by positivity)
  refine ⟨hpow, ?_⟩
  rcases eq_or_lt_of_le hP.1.twoLeDeg with hdeg2 | hdeg_gt2
  · obtain ⟨habs3, hquad⟩ := quadratic_lehmerCandidate_mahlerMeasure_ge hP.1 hdeg2.symm
    have hM2 : (2 : ℝ) ≤ intMahlerMeasure P := by
      have : (3 : ℝ) ≤ |(P.coeff 1 : ℝ)| := by exact_mod_cast habs3
      linarith
    exact (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)).trans hM2
  · have hd4 : 4 ≤ d := by rcases hP.1.evenDeg with ⟨t, ht⟩; omega
    have hrpow_d := rpow_le_of_pow_le_pow (by norm_num) hP.1.intMahlerMeasure_pos (by omega) hpow
    have hexp : (2 : ℝ) / 5 ≤ (d : ℝ) / ((2 * d + 2 : ℕ) : ℝ) := by
      have hd4R : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans hrpow_d

/-- **Interior Single-Lift Bound (`2 ≤ δ` and `2δ + 3 ≤ m`)**:
For every `m, r` with `2 ≤ singleClassDelta m r` and `2 * singleClassDelta m r + 3 ≤ m`, every
`P ∈ 𝒫_{m, r}` satisfies
`min (17 / 10) ((m / (2δ + 2))^(4 / 5)) ≤ intMahlerMeasure P`. -/
theorem interior_single_lift_mahler_bound {m : ℕ} {r : ℤ} {P : ℤ[X]}
    (hδ2 : 2 ≤ singleClassDelta m r) (hm : 2 * singleClassDelta m r + 3 ≤ m)
    (hP : InSingleResidueClass (m : ℤ) r P) :
    min ((17 : ℝ) / 10) (((m : ℝ) / (2 * (singleClassDelta m r : ℝ) + 2)) ^ ((4 : ℝ) / 5)) ≤
      intMahlerMeasure P := by
  set δ : ℕ := singleClassDelta m r
  set c : ℤ := singleClassCenteredShift m r
  set d : ℕ := P.natDegree
  have hc_abs : |c| = (δ : ℤ) := (Int.natCast_natAbs c).symm
  obtain ⟨_, _, _, hcdvd⟩ := exists_shift_eq_singleClassDelta (by omega : 1 ≤ m) r
  rcases eq_or_lt_of_le hP.1.twoLeDeg with hdeg2 | hdeg_gt2
  · obtain ⟨habs3, hquad⟩ := quadratic_lehmerCandidate_mahlerMeasure_ge hP.1 hdeg2.symm
    have hM2 : (2 : ℝ) ≤ intMahlerMeasure P := by
      have : (3 : ℝ) ≤ |(P.coeff 1 : ℝ)| := by exact_mod_cast habs3
      linarith
    exact (min_le_left _ _).trans (by linarith)
  · have hd4 : 4 ≤ d := by rcases hP.1.evenDeg with ⟨t, ht⟩; omega
    set E : ℤ[X] := (1 + C c * X) - X ^ d * (C c + X)
    have hE_exp : E = C 1 + C c * X + C (-c) * X ^ d + C (-1) * X ^ (d + 1) := by
      dsimp [E]; rw [pow_succ]; simp [sub_eq_add_neg]; ring
    have hEdeg : E.natDegree ≤ d + 1 := by
      rw [hE_exp]; exact four_term_lift_natDegree_le 1 c (-c) (-1) (by omega)
    by_cases hres0 : P.resultant E d (d + 1) = 0
    · refine (min_le_left _ _).trans ?_
      rcases eq_or_lt_of_le hδ2 with hδ_eq2 | hδ_ge3
      · have hc_abs2 : |c| = 2 := by omega
        rcases eq_or_eq_neg_of_abs_eq hc_abs2 with hc_pos2 | hc_neg2
        · have hA0 : P.resultant ((1 + C 2 * X) - X ^ d * (C 2 + X)) d (d + 1) = 0 := by
            have heq : ((1 + C 2 * X) - X ^ d * (C 2 + X) : ℤ[X]) = E := by
              dsimp [E]; rw [hc_pos2]
            rw [heq]; exact hres0
          have hM2 := mahlerMeasure_ge_2_of_resultant_first_lift_3_eq_zero hP.1 hA0
          linarith
        · have hC0 : P.resultant ((1 - C 2 * X) + X ^ d * (C 2 - X)) d (d + 1) = 0 := by
            have heq : ((1 - C 2 * X) + X ^ d * (C 2 - X) : ℤ[X]) = E := by
              dsimp [E]; rw [hc_neg2]; simp [sub_eq_add_neg]; ring
            rw [heq]; exact hres0
          exact mahlerMeasure_ge_17_div_10_of_resultant_first_lift_neg1_eq_zero hP.1 hd4 hC0
      · have hE0 : E.coeff 0 = 1 := by
          rw [hE_exp, coeff_add, coeff_add, coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero,
            mul_zero, coeff_C_mul, coeff_X_pow,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero,
            coeff_C_mul, coeff_X_pow,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero]
          ring
        have hEd1 : E.coeff (d + 1) = -1 := by
          rw [hE_exp, coeff_add, coeff_add, coeff_add, coeff_C_of_ne_zero (by omega),
            coeff_C_mul, coeff_X, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero,
            coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero,
            coeff_C_mul, coeff_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
          ring
        let φQ := Int.castRingHom ℚ
        let φC := Int.castRingHom ℂ
        have hprod : ((((P.map φC).roots).map (E.map φC).eval).prod : ℂ) = 0 := by
          rw [← complex_resultant_eq_prod_eval_of_monic P E (d + 1) hP.1.monic hEdeg, hres0,
            Int.cast_zero]
        rw [Multiset.prod_eq_zero_iff] at hprod
        rcases Multiset.mem_map.mp hprod with ⟨α, hαroot, hEα⟩
        have hPα : (P.map φC).eval α = 0 := (mem_roots (hP.1.monic.map φC).ne_zero).mp hαroot
        have hPQ_irred : Irreducible (P.map φQ) :=
          (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hP.1.monic).mp
            hP.1.irreducible
        have hdvdQ : P.map φQ ∣ E.map φQ := by
          by_contra hndvd
          rcases hPQ_irred.coprime_iff_not_dvd.mpr hndvd with ⟨A, B, hAB⟩
          have hABC := congrArg (fun F : ℚ[X] ↦ (F.map (algebraMap ℚ ℂ)).eval α) hAB
          have hmapP : (P.map φQ).map (algebraMap ℚ ℂ) = P.map φC := by
            rw [Polynomial.map_map]; congr 1
          have hmapE : (E.map φQ).map (algebraMap ℚ ℂ) = E.map φC := by
            rw [Polynomial.map_map]; congr 1
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, hmapP, hmapE,
            eval_add, eval_mul, eval_one, hPα, hEα, mul_zero, add_zero] at hABC
          exact zero_ne_one hABC
        rcases hdvdQ with ⟨L, hL⟩
        have hEQ_deg : (E.map φQ).natDegree = d + 1 := by
          refine le_antisymm (natDegree_map_le.trans hEdeg) (Polynomial.le_natDegree_of_ne_zero ?_)
          rw [coeff_map, hEd1]; simp [φQ]
        have hL_ne : L ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hL; rw [hL, natDegree_zero] at hEQ_deg; omega
        have hL_deg : L.natDegree = 1 := by
          have hmul := Polynomial.natDegree_mul (hP.1.monic.map φQ).ne_zero hL_ne
          rw [← hL, hEQ_deg, hP.1.monic.natDegree_map φQ] at hmul; omega
        have hL_form : L = C (L.coeff 1) * X + C (L.coeff 0) :=
          Polynomial.eq_X_add_C_of_natDegree_le_one hL_deg.le
        have hL0 : L.coeff 0 = 1 := by
          have hc0 := congrArg (fun F : ℚ[X] ↦ F.coeff 0) hL
          simp only [mul_coeff_zero, coeff_map, hP.1.coeff_zero_eq_one, eq_intCast,
            Int.cast_one, one_mul] at hc0
          rw [hE0] at hc0; simpa using hc0.symm
        have hL1 : L.coeff 1 = -1 := by
          have hld : (E.map φQ).leadingCoeff = (P.map φQ).leadingCoeff * L.leadingCoeff := by
            rw [hL, Polynomial.leadingCoeff_mul]
          rw [← Polynomial.coeff_natDegree, hEQ_deg, coeff_map, hEd1,
            (hP.1.monic.map φQ).leadingCoeff, one_mul, ← Polynomial.coeff_natDegree, hL_deg] at hld
          simpa [φQ] using hld.symm
        have hL_eq : L = ((1 - X : ℤ[X]).map φQ) := by
          rw [hL_form, hL1, hL0]; simp [φQ]; ring
        rw [hL_eq, ← Polynomial.map_mul] at hL
        have hfac : E = P * (1 - X) := Polynomial.map_injective φQ φQ.injective_int hL
        have hcomp := comparison_poly_mahlerMeasure_ge hP.1 hd4 (by omega : 3 ≤ |c|) hfac
        have hc3R : (3 : ℝ) ≤ |(c : ℝ)| := by
          have : ((3 : ℤ) : ℝ) ≤ ((|c| : ℤ) : ℝ) := by exact_mod_cast (show (3 : ℤ) ≤ |c| by omega)
          simpa using this
        linarith
    · refine (min_le_right _ _).trans ?_
      obtain ⟨Q₀, hQ₀⟩ := single_class_general_telescoping_mod hP
      rcases hcdvd with ⟨q₁, hq₁⟩
      have hE_mod : E = C (m : ℤ) * (Q₀ - C q₁ * (X - X ^ d)) + P * (1 - X) := by
        have hCrm1 : C (r - 1) = C c + C (m : ℤ) * C q₁ := by
          have : r - 1 = c + (m : ℤ) * q₁ := by linarith
          rw [this, map_add, map_mul]
        calc
          E = ((1 + C (r - 1) * X) - X ^ d * (C (r - 1) + X)) -
                C (m : ℤ) * (C q₁ * (X - X ^ d)) := by dsimp [E]; rw [hCrm1]; ring
          _ = (C (m : ℤ) * Q₀ + P * (1 - X)) - C (m : ℤ) * (C q₁ * (X - X ^ d)) := by rw [hQ₀]
          _ = C (m : ℤ) * (Q₀ - C q₁ * (X - X ^ d)) + P * (1 - X) := by ring
      have h1mX : (1 - X : ℤ[X]).natDegree + P.natDegree ≤ d + 1 := by
        have hle1 : (1 - X : ℤ[X]).natDegree ≤ 1 := by
          simpa using cyclotomic_binomial_sub_natDegree_le 1 1
        omega
      have hres_ge := pow_le_abs_resultant_of_dvd (by omega : (0 : ℤ) < (m : ℤ))
        (pow_dvd_resultant_of_mod_mul P E (1 - X) (Q₀ - C q₁ * (X - X ^ d)) (m : ℤ) (d + 1)
          h1mX hE_mod)
        hres0
      have hE_sup : ∀ z : ℂ, ‖z‖ = 1 →
          ‖(E.map (Int.castRingHom ℂ)).eval z‖ ≤ 2 * (δ : ℝ) + 2 := by
        intro z hz
        have hzd : ‖z ^ d‖ = 1 := by rw [norm_pow, hz, one_pow]
        have hev : (E.map (Int.castRingHom ℂ)).eval z =
            (1 + (c : ℂ) * z) - z ^ d * ((c : ℂ) + z) := by dsimp [E]; simp
        rw [hev]
        have hc_absR : |(c : ℝ)| = (δ : ℝ) := by
          have : ((|c| : ℤ) : ℝ) = ((δ : ℤ) : ℝ) := by rw [hc_abs]
          simpa using this
        have h1 : ‖(1 : ℂ) + (c : ℂ) * z‖ ≤ 1 + (δ : ℝ) := by
          calc
            ‖(1 : ℂ) + (c : ℂ) * z‖ ≤ ‖(1 : ℂ)‖ + ‖(c : ℂ) * z‖ := norm_add_le _ _
            _ = 1 + |(c : ℝ)| := by rw [norm_one, norm_mul, hz, mul_one, Complex.norm_intCast]
            _ = 1 + (δ : ℝ) := by rw [hc_absR]
        have h2 : ‖z ^ d * ((c : ℂ) + z)‖ ≤ (δ : ℝ) + 1 := by
          rw [norm_mul, hzd, one_mul]
          calc
            ‖(c : ℂ) + z‖ ≤ ‖(c : ℂ)‖ + ‖z‖ := norm_add_le _ _
            _ = |(c : ℝ)| + 1 := by rw [hz, Complex.norm_intCast]
            _ = (δ : ℝ) + 1 := by rw [hc_absR]
        linarith [norm_sub_le ((1 : ℂ) + (c : ℂ) * z) (z ^ d * ((c : ℂ) + z))]
      have hden_pos : (0 : ℝ) < 2 * (δ : ℝ) + 2 := by positivity
      have hres_le := abs_resultant_le_sup_pow_mul_intMahlerMeasure_pow P E (d + 1)
        hP.1.monic hEdeg hden_pos.le hE_sup
      have hpow_d : ((m : ℝ) / (2 * (δ : ℝ) + 2)) ^ d ≤ (intMahlerMeasure P) ^ (d + 1) := by
        rw [div_pow, div_le_iff₀ (pow_pos hden_pos d), mul_comm ((intMahlerMeasure P) ^ (d + 1))]
        exact hres_ge.trans hres_le
      have hbase_ge1 : (1 : ℝ) ≤ (m : ℝ) / (2 * (δ : ℝ) + 2) := by
        rw [one_le_div hden_pos]
        have hmR : ((2 * δ + 3 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        push_cast at hmR
        linarith
      have hrpow_d := rpow_le_of_pow_le_pow hbase_ge1 hP.1.intMahlerMeasure_pos (by omega) hpow_d
      have hexp : (4 : ℝ) / 5 ≤ (d : ℝ) / ((d + 1 : ℕ) : ℝ) := by
        have hd4R : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
        rw [Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by norm_num) (by linarith)]
        linarith
      exact (Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp).trans hrpow_d

/-! ## Explicit Bilu-Free Single-Class Constant and Domination of the Corollary 1.1 Upper Envelope -/

/-- Closed-form elementary resultant lower bound across all single residue classes `𝒫_{m, r}`
(`m ≥ 2`, `r ∈ ℤ`), constructed to strictly dominate Jha–Thangadurai `Corollary 1.1` across all
`2 ≤ δ(m, r)` with `2 δ(m, r) < m`. It is not a pointwise best-known record across specialized
classes (for example, Jha–Thangadurai Theorems 1.2, 5.1, and 6.1 give `2^(3 / 7) ≈ 1.3459` vs.
`2^(2 / 5) ≈ 1.3195` at `m = 5, δ = 2` and stronger `r = 3` bounds for `m ≥ 11`, and
`TruthMines.LehmerMahlerCongruenceBounds` gives `(49 / 24)^(2 / 5) ≈ 1.3304` vs.
`(7 / 6)^(4 / 5) ≈ 1.1312` at `(m, r) ∈ {(7, 3), (7, 6)}`). -/
noncomputable def biluFreeSingleClassConstant (m : ℕ) (r : ℤ) : ℝ :=
  let δ := singleClassDelta m r
  if δ = 0 then
    (Real.sqrt ((m : ℝ) ^ 2 + 1) / 2) ^ ((4 : ℝ) / 5)
  else if (m : ℤ) ∣ r then
    Real.sqrt ((m : ℝ) ^ 2 + 1) / 2
  else if δ = 1 then
    if m = 3 then ((3 : ℝ) / 2) ^ ((2 : ℝ) / 5) else (((m : ℝ) + 1) / 4) ^ ((4 : ℝ) / 5)
  else if 2 * δ = m then
    (Real.sqrt ((δ : ℝ) ^ 2 + 1) / 2) ^ ((4 : ℝ) / 5)
  else if m = 2 * δ + 1 then
    if δ = 2 then (2 : ℝ) ^ ((2 : ℝ) / 5) else ((m : ℝ) / 6) ^ ((4 : ℝ) / 5)
  else if m = 2 * δ + 2 then
    if singleClassCenteredShift m r = (δ : ℤ) then
      Real.sqrt (((δ : ℝ) + 1) ^ 2 + 1) / 2
    else if δ = 2 then
      (2 : ℝ) ^ ((2 : ℝ) / 5)
    else
      (((δ : ℝ) + 2) / 4) ^ ((4 : ℝ) / 5)
  else
    let base := min ((17 : ℝ) / 10) (((m : ℝ) / (2 * (δ : ℝ) + 2)) ^ ((4 : ℝ) / 5))
    if 17 ≤ m ∧ 3 ≤ δ then
      max base
        (min (max (2 : ℝ) ((δ : ℝ) - 2))
          (((m : ℝ) / (4 * (Nat.sqrt m : ℝ))) ^ ((4 : ℝ) / 5)))
    else
      base

/-- Two-term upper envelope `min{log(3/2), Δ / 40}` (where `Δ = log(m / (2δ))`) retaining two of the
five terms in Jha and Thangadurai's `Corollary 1.1` Eq. (1.2) exponent `η(m, δ)`, so
`η(m, δ) ≤ jhaThangaduraiEtaEnvelope m δ` and
`exp(η(m, δ)) ≤ exp(jhaThangaduraiEtaEnvelope m δ)`. -/
noncomputable def jhaThangaduraiEtaEnvelope (m δ : ℕ) : ℝ :=
  min (Real.log ((3 : ℝ) / 2)) (Real.log ((m : ℝ) / (2 * (δ : ℝ))) / 40)

/-- **Theorem 3A — Explicit Elementary Resultant Constants Across All `(m, r)` (`m ≥ 2`)**:
For every modulus `m ≥ 2` and every residue `r ∈ ℤ`,
`1 < biluFreeSingleClassConstant m r`, and every `P ∈ 𝒫_{m, r}` satisfies
`biluFreeSingleClassConstant m r ≤ intMahlerMeasure P` (providing an explicit-constant resultant
re-proof of the qualitative gap in Jha–Thangadurai `Theorem 1.1`). -/
theorem biluFreeSingleClassConstant_gt_one_and_le_mahlerMeasure {m : ℕ} (hm : 2 ≤ m) (r : ℤ) :
    1 < biluFreeSingleClassConstant m r ∧
      (∀ P : ℤ[X], InSingleResidueClass (m : ℤ) r P →
        biluFreeSingleClassConstant m r ≤ intMahlerMeasure P) := by
  set δ : ℕ := singleClassDelta m r
  set c : ℤ := singleClassCenteredShift m r
  have hc_abs : |c| = (δ : ℤ) := (Int.natCast_natAbs c).symm
  obtain ⟨_, _, h2δ_le_m, hcdvd⟩ := exists_shift_eq_singleClassDelta (by omega : 1 ≤ m) r
  change (m : ℤ) ∣ (r - 1 - c) at hcdvd
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsqrt_m_gt1 : 1 < Real.sqrt ((m : ℝ) ^ 2 + 1) / 2 := by
    rw [one_lt_div (by norm_num), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  dsimp [biluFreeSingleClassConstant]
  change (1 < if δ = 0 then _ else _) ∧ _
  by_cases hδ0 : δ = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hδ0)]
    refine ⟨Real.one_lt_rpow hsqrt_m_gt1 (by norm_num), fun P hP ↦ ?_⟩
    have hc0 : c = 0 := abs_eq_zero.mp (by omega)
    have hdvd1 : (m : ℤ) ∣ (r - 1) := by rw [hc0, sub_zero] at hcdvd; exact hcdvd
    exact (single_class_1_bernoulli_mahler_bound hm hdvd1 hP).2
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hδ0)]
    by_cases hmr : (m : ℤ) ∣ r
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hmr)]
      refine ⟨hsqrt_m_gt1, fun P hP ↦ ?_⟩
      exact (single_class_0_bernoulli_mahler_bound hm hmr hP).2
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hmr)]
      by_cases hδ1 : δ = 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hδ1)]
        have hc1_cases : c = 1 ∨ c = -1 := eq_or_eq_neg_of_abs_eq (by omega : |c| = 1)
        have hc_eq1 : c = 1 := by
          rcases hc1_cases with h1 | hneg1
          · exact h1
          · exfalso
            apply hmr
            rcases hcdvd with ⟨k, hk⟩
            exact ⟨k, by rw [hneg1] at hk; linarith⟩
        have hm3 : 3 ≤ m := by
          by_contra hlt3
          have hm2 : (m : ℤ) = 2 := by omega
          apply hmr
          rcases hcdvd with ⟨k, hk⟩
          exact ⟨k + 1, by rw [hm2, hc_eq1] at hk; rw [hm2]; linarith⟩
        have hP2_of : ∀ P : ℤ[X], InSingleResidueClass (m : ℤ) r P →
            InSingleResidueClass (m : ℤ) 2 P := by
          intro P hP
          refine ⟨hP.1, fun j hj1 hjd ↦ ?_⟩
          rcases hP.2 j hj1 hjd with ⟨k₁, hk₁⟩
          rcases hcdvd with ⟨k₂, hk₂⟩
          rw [hc_eq1] at hk₂
          exact ⟨k₁ + k₂, by linear_combination hk₁ + hk₂⟩
        by_cases hm_eq3 : m = 3
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hm_eq3)]
          refine ⟨Real.one_lt_rpow (by norm_num) (by norm_num), fun P hP ↦ ?_⟩
          have hP32 : InSingleResidueClass 3 2 P := by
            have htmp := hP2_of P hP
            have hm3Z : (m : ℤ) = 3 := by omega
            rwa [hm3Z] at htmp
          exact (single_class_2_mod_3_nonreciprocal_mahler_bound hP32).2
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hm_eq3)]
          have hm4 : 4 ≤ m := by omega
          have hm4R : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
          refine ⟨Real.one_lt_rpow (by linarith) (by norm_num), fun P hP ↦ ?_⟩
          exact (single_class_2_weighted_mahler_bound hm4 (hP2_of P hP)).2
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hδ1)]
        have hδ2 : 2 ≤ δ := by omega
        by_cases h2δ_eq : 2 * δ = m
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2δ_eq)]
          have hδR : (2 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ2
          have hsqrt_δ_gt1 : 1 < Real.sqrt ((δ : ℝ) ^ 2 + 1) / 2 := by
            rw [one_lt_div (by norm_num), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
            exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
          refine ⟨Real.one_lt_rpow hsqrt_δ_gt1 (by norm_num), fun P hP ↦ ?_⟩
          have h2δZ : (m : ℤ) = 2 * (δ : ℤ) := by omega
          have hP_δ1 : InSingleResidueClass (δ : ℤ) 1 P := by
            refine ⟨hP.1, fun j hj1 hjd ↦ ?_⟩
            rcases hP.2 j hj1 hjd with ⟨k₁, hk₁⟩
            rcases hcdvd with ⟨k₂, hk₂⟩
            rw [h2δZ] at hk₁ hk₂
            rcases eq_or_eq_neg_of_abs_eq hc_abs with hc_pos | hc_neg
            · rw [hc_pos] at hk₂
              exact ⟨2 * (k₁ + k₂) + 1, by linear_combination hk₁ + hk₂⟩
            · rw [hc_neg] at hk₂
              exact ⟨2 * (k₁ + k₂) - 1, by linear_combination hk₁ + hk₂⟩
          exact (single_class_1_bernoulli_mahler_bound hδ2 (by simp) hP_δ1).2
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2δ_eq)]
          by_cases hm_odd_bd : m = 2 * δ + 1
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hm_odd_bd)]
            by_cases hδ_eq2 : δ = 2
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hδ_eq2)]
              refine ⟨Real.one_lt_rpow (by norm_num) (by norm_num), fun P hP ↦ ?_⟩
              have hm5Z : (m : ℤ) = 5 := by omega
              have hP5 : InSingleResidueClass 5 r P := by rwa [hm5Z] at hP
              have hdelta5 : singleClassDelta 5 r = 2 := by
                have hm5 : m = 5 := by omega
                rw [← hm5]; exact hδ_eq2
              exact (single_class_mod_5_paired_bound hdelta5 hP5).2
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hδ_eq2)]
              have hδ3 : 3 ≤ δ := by omega
              have hm7 : 7 ≤ m := by omega
              have hm7R : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm7
              refine ⟨Real.one_lt_rpow (by linarith) (by norm_num), fun P hP ↦ ?_⟩
              have hmZ : (m : ℤ) = ((2 * δ + 1 : ℕ) : ℤ) := by rw [hm_odd_bd]
              have hmZ' : ((2 * δ + 1 : ℕ) : ℤ) = 2 * (δ : ℤ) + 1 := by omega
              rcases eq_or_eq_neg_of_abs_eq hc_abs with hc_pos | hc_neg
              · have hP_pos : InSingleResidueClass ((2 * δ + 1 : ℕ) : ℤ) ((δ : ℤ) + 1) P := by
                  refine ⟨hP.1, fun j hj1 hjd ↦ ?_⟩
                  rcases hP.2 j hj1 hjd with ⟨k₁, hk₁⟩
                  rcases hcdvd with ⟨k₂, hk₂⟩
                  rw [hc_pos] at hk₂
                  rw [hmZ] at hk₁ hk₂
                  exact ⟨k₁ + k₂, by linear_combination hk₁ + hk₂⟩
                have hb := (odd_boundary_pos_doubled_mahler_bound hδ3 hP_pos).2
                have hm_cast : (m : ℝ) = 2 * (δ : ℝ) + 1 := by
                  rw [hm_odd_bd]; push_cast; ring
                rwa [hm_cast]
              · have hP_neg : InSingleResidueClass ((2 * δ + 1 : ℕ) : ℤ) ((δ : ℤ) + 2) P := by
                  refine ⟨hP.1, fun j hj1 hjd ↦ ?_⟩
                  rcases hP.2 j hj1 hjd with ⟨k₁, hk₁⟩
                  rcases hcdvd with ⟨k₂, hk₂⟩
                  rw [hc_neg] at hk₂
                  rw [hmZ] at hk₁ hk₂
                  exact ⟨k₁ + k₂ - 1, by linear_combination hk₁ + hk₂ + hmZ'⟩
                have hb := (odd_boundary_neg_doubled_mahler_bound hδ3 hP_neg).2
                have hm_cast : (m : ℝ) = 2 * (δ : ℝ) + 1 := by
                  rw [hm_odd_bd]; push_cast; ring
                rwa [hm_cast]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hm_odd_bd)]
            by_cases hm_even_bd : m = 2 * δ + 2
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hm_even_bd)]
              set q : ℕ := δ + 1
              have hq3 : 3 ≤ q := by omega
              have hmZ : (m : ℤ) = 2 * (q : ℤ) := by dsimp [q]; omega
              have hqZ : (δ : ℤ) = (q : ℤ) - 1 := by dsimp [q]; omega
              by_cases hc_pos : c = (δ : ℤ)
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hc_pos)]
                have hqR : (3 : ℝ) ≤ ((δ : ℝ) + 1) := by
                  have : (2 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ2
                  linarith
                have hgt1 : 1 < Real.sqrt (((δ : ℝ) + 1) ^ 2 + 1) / 2 := by
                  rw [one_lt_div (by norm_num), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
                  exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
                refine ⟨hgt1, fun P hP ↦ ?_⟩
                have hPq0 : InSingleResidueClass (q : ℤ) 0 P := by
                  refine ⟨hP.1, fun j hj1 hjd ↦ ?_⟩
                  rcases hP.2 j hj1 hjd with ⟨k₁, hk₁⟩
                  rcases hcdvd with ⟨k₂, hk₂⟩
                  rw [hc_pos, hqZ] at hk₂
                  rw [hmZ] at hk₁ hk₂
                  exact ⟨2 * (k₁ + k₂) + 1, by linear_combination hk₁ + hk₂⟩
                have hb := (single_class_0_bernoulli_mahler_bound (by omega : 2 ≤ q)
                  (dvd_zero (q : ℤ)) hPq0).2
                have hq_cast : (q : ℝ) = (δ : ℝ) + 1 := by dsimp [q]; push_cast; ring
                rwa [← hq_cast]
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hc_pos)]
                have hc_neg : c = -(δ : ℤ) := by
                  rcases eq_or_eq_neg_of_abs_eq hc_abs with hp | hn
                  · exact (hc_pos hp).elim
                  · exact hn
                have hPq2_of : ∀ P : ℤ[X], InSingleResidueClass (m : ℤ) r P →
                    InSingleResidueClass (q : ℤ) 2 P := by
                  intro P hP
                  refine ⟨hP.1, fun j hj1 hjd ↦ ?_⟩
                  rcases hP.2 j hj1 hjd with ⟨k₁, hk₁⟩
                  rcases hcdvd with ⟨k₂, hk₂⟩
                  rw [hc_neg, hqZ] at hk₂
                  rw [hmZ] at hk₁ hk₂
                  exact ⟨2 * (k₁ + k₂) - 1, by linear_combination hk₁ + hk₂⟩
                by_cases hδ_eq2 : δ = 2
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hδ_eq2)]
                  refine ⟨Real.one_lt_rpow (by norm_num) (by norm_num), fun P hP ↦ ?_⟩
                  have hP65 : InSingleResidueClass 6 5 P := by
                    refine ⟨hP.1, fun j hj1 hjd ↦ ?_⟩
                    rcases hP.2 j hj1 hjd with ⟨k₁, hk₁⟩
                    rcases hcdvd with ⟨k₂, hk₂⟩
                    have hm6Z : (m : ℤ) = 6 := by omega
                    have hc2 : c = -2 := by omega
                    rw [hm6Z] at hk₁ hk₂
                    rw [hc2] at hk₂
                    exact ⟨k₁ + k₂ - 1, by omega⟩
                  exact (single_class_5_mod_6_mahler_bound hP65).2
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hδ_eq2)]
                  have hδ3 : 3 ≤ δ := by omega
                  have hq4 : 4 ≤ q := by omega
                  have hδ3R : (3 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ3
                  refine ⟨Real.one_lt_rpow (by linarith) (by norm_num), fun P hP ↦ ?_⟩
                  have hb := (single_class_2_weighted_mahler_bound hq4 (hPq2_of P hP)).2
                  have hq1_cast : (q : ℝ) + 1 = (δ : ℝ) + 2 := by dsimp [q]; push_cast; ring
                  rwa [← hq1_cast]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hm_even_bd)]
              have hm_int : 2 * δ + 3 ≤ m := by omega
              have hm_intR : 2 * (δ : ℝ) + 3 ≤ (m : ℝ) := by
                have : ((2 * δ + 3 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_int
                push_cast at this; exact this
              have hbase_gt1 :
                  1 < min ((17 : ℝ) / 10) (((m : ℝ) / (2 * (δ : ℝ) + 2)) ^ ((4 : ℝ) / 5)) := by
                refine lt_min (by norm_num) (Real.one_lt_rpow ?_ (by norm_num))
                rw [one_lt_div (by positivity)]
                linarith
              by_cases hthue : 17 ≤ m ∧ 3 ≤ δ
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hthue)]
                refine ⟨hbase_gt1.trans_le (le_max_left _ _), fun P hP ↦ ?_⟩
                exact max_le (interior_single_lift_mahler_bound hδ2 hm_int hP)
                  (thue_single_class_unbounded_delta_growth hthue.1 hthue.2 hP).1
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hthue)]
                refine ⟨hbase_gt1, fun P hP ↦ ?_⟩
                exact interior_single_lift_mahler_bound hδ2 hm_int hP

/-- **Theorem 3B — Strict Domination of the Two-Term `Corollary 1.1` Upper Envelope Across All
`2 ≤ δ` and `2δ < m`**:
For every modulus `m` and residue `r` with `2 ≤ singleClassDelta m r` and
`2 * singleClassDelta m r < m`,
`Real.exp (jhaThangaduraiEtaEnvelope m (singleClassDelta m r)) < biluFreeSingleClassConstant m r`
(and hence `biluFreeSingleClassConstant m r` strictly exceeds the exact five-term `Corollary 1.1`
constant `exp(η(m, δ))`). -/
theorem jhaThangaduraiCorollary11_lt_biluFreeSingleClassConstant {m : ℕ} {r : ℤ}
    (hδ2 : 2 ≤ singleClassDelta m r) (h2δ_lt : 2 * singleClassDelta m r < m) :
    Real.exp (jhaThangaduraiEtaEnvelope m (singleClassDelta m r)) <
      biluFreeSingleClassConstant m r := by
  set δ : ℕ := singleClassDelta m r
  have hδR : (2 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ2
  have hm5 : 5 ≤ m := by omega
  have hmR : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
  have h2δ_pos : (0 : ℝ) < 2 * (δ : ℝ) := by linarith
  have hratio_gt1 : 1 < (m : ℝ) / (2 * (δ : ℝ)) := by
    rw [one_lt_div h2δ_pos]
    have : ((2 * δ : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast h2δ_lt
    push_cast at this; exact this
  have hexp_le_32 : Real.exp (jhaThangaduraiEtaEnvelope m δ) ≤ (3 : ℝ) / 2 := by
    calc
      Real.exp (jhaThangaduraiEtaEnvelope m δ)
          ≤ Real.exp (Real.log ((3 : ℝ) / 2)) := Real.exp_le_exp.mpr (min_le_left _ _)
      _ = (3 : ℝ) / 2 := Real.exp_log (by norm_num)
  have hexp_le_40 :
      Real.exp (jhaThangaduraiEtaEnvelope m δ) ≤
        ((m : ℝ) / (2 * (δ : ℝ))) ^ ((1 : ℝ) / 40) := by
    calc
      Real.exp (jhaThangaduraiEtaEnvelope m δ)
          ≤ Real.exp (Real.log ((m : ℝ) / (2 * (δ : ℝ))) / 40) :=
            Real.exp_le_exp.mpr (min_le_right _ _)
      _ = ((m : ℝ) / (2 * (δ : ℝ))) ^ ((1 : ℝ) / 40) := by
            rw [Real.rpow_def_of_pos (zero_lt_one.trans hratio_gt1)]
            congr 1; ring
  have hmr_not_dvd : ¬ ((m : ℤ) ∣ r) := by
    intro hdvd
    rcases hdvd with ⟨k, hk⟩
    obtain ⟨hmin, _, _, _⟩ := exists_shift_eq_singleClassDelta (by omega : 1 ≤ m) r
    have hle1 : (δ : ℤ) ≤ 1 := by
      have h := hmin (-k)
      have heq : r - 1 + (-k) * (m : ℤ) = -1 := by linarith
      rw [heq] at h
      change (δ : ℤ) ≤ |-1| at h
      norm_num at h
      exact_mod_cast h
    omega
  dsimp [biluFreeSingleClassConstant]
  change _ < (if δ = 0 then _ else _)
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ (δ = 0))), ite_eq_right_of_eq_false _ _ (eq_false hmr_not_dvd),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ (δ = 1))), ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ (2 * δ = m)))]
  by_cases hm_odd_bd : m = 2 * δ + 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hm_odd_bd)]
    by_cases hδ_eq2 : δ = 2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hδ_eq2)]
      have h40_lt : ((m : ℝ) / (2 * (δ : ℝ))) ^ ((1 : ℝ) / 40) < (2 : ℝ) ^ ((2 : ℝ) / 5) := by
        have hm_eq5 : m = 5 := by omega
        rw [hm_eq5, hδ_eq2]
        push_cast
        have hself : ((5 : ℝ) / (2 * 2)) ^ ((1 : ℝ) / 40) ≤ (5 : ℝ) / 4 := by
          have : (5 : ℝ) / (2 * 2) = (5 : ℝ) / 4 := by norm_num
          rw [this]
          exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
        have h54 : (5 : ℝ) / 4 < (2 : ℝ) ^ ((2 : ℝ) / 5) := by
          have hp5 : ((5 : ℝ) / 4) ^ 5 < ((2 : ℝ) ^ ((2 : ℝ) / 5)) ^ 5 := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ ((2 : ℝ) / 5)) 5, ← Real.rpow_mul (by norm_num)]
            norm_num
          exact lt_of_pow_lt_pow_left₀ 5 (by positivity) hp5
        exact hself.trans_lt h54
      exact hexp_le_40.trans_lt h40_lt
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hδ_eq2)]
      have hδ3 : 3 ≤ δ := by omega
      by_cases hδ_eq3 : δ = 3
      · have hm_eq7 : m = 7 := by omega
        refine hexp_le_40.trans_lt ?_
        rw [hm_eq7, hδ_eq3]
        push_cast
        have heq76 : ((7 : ℝ) / (2 * 3)) = (7 : ℝ) / 6 := by norm_num
        rw [heq76]
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      · have hδ4 : 4 ≤ δ := by omega
        have hδ4R : (4 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ4
        have hm9R : (9 : ℝ) ≤ (m : ℝ) := by
          have : 9 ≤ m := by omega
          exact_mod_cast this
        have hratio_le : (m : ℝ) / (2 * (δ : ℝ)) ≤ 9 / 8 := by
          have hm_cast : (m : ℝ) = 2 * (δ : ℝ) + 1 := by rw [hm_odd_bd]; push_cast; ring
          rw [hm_cast, div_le_iff₀ h2δ_pos]
          linarith
        have h40_le : ((m : ℝ) / (2 * (δ : ℝ))) ^ ((1 : ℝ) / 40) ≤ 9 / 8 :=
          (Real.rpow_le_self_of_one_le hratio_gt1.le (by norm_num)).trans hratio_le
        have h98_lt : (9 : ℝ) / 8 < ((3 : ℝ) / 2) ^ ((4 : ℝ) / 5) := by
          have hp5 : ((9 : ℝ) / 8) ^ 5 < (((3 : ℝ) / 2) ^ ((4 : ℝ) / 5)) ^ 5 := by
            rw [← Real.rpow_natCast (((3 : ℝ) / 2) ^ ((4 : ℝ) / 5)) 5,
              ← Real.rpow_mul (by norm_num)]
            norm_num
          exact lt_of_pow_lt_pow_left₀ 5 (by positivity) hp5
        have h32_le : ((3 : ℝ) / 2) ^ ((4 : ℝ) / 5) ≤ ((m : ℝ) / 6) ^ ((4 : ℝ) / 5) :=
          Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
        exact (hexp_le_40.trans h40_le).trans_lt (h98_lt.trans_le h32_le)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hm_odd_bd)]
    by_cases hm_even_bd : m = 2 * δ + 2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hm_even_bd)]
      split_ifs with hc_pos hδ_eq2
      · have hgt32 : (3 : ℝ) / 2 < Real.sqrt (((δ : ℝ) + 1) ^ 2 + 1) / 2 := by
          rw [div_lt_div_iff_of_pos_right (by norm_num),
            ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
        exact hexp_le_32.trans_lt hgt32
      · have hm_eq6 : m = 6 := by omega
        change δ = 2 at hδ_eq2
        refine hexp_le_40.trans_lt ?_
        rw [hm_eq6, hδ_eq2]
        push_cast
        have hratio64 : ((6 : ℝ) / (2 * 2)) = (3 : ℝ) / 2 := by norm_num
        rw [hratio64]
        have hp40 : (((3 : ℝ) / 2) ^ ((1 : ℝ) / 40)) ^ 40 < ((2 : ℝ) ^ ((2 : ℝ) / 5)) ^ 40 := by
          rw [← Real.rpow_natCast _ 40, ← Real.rpow_natCast _ 40,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
          norm_num
        exact lt_of_pow_lt_pow_left₀ 40 (by positivity) hp40
      · have hδ3 : 3 ≤ δ := by omega
        have hδ3R : (3 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ3
        have hratio_le : (m : ℝ) / (2 * (δ : ℝ)) ≤ 4 / 3 := by
          have hm_cast : (m : ℝ) = 2 * (δ : ℝ) + 2 := by rw [hm_even_bd]; push_cast; ring
          rw [hm_cast, div_le_iff₀ h2δ_pos]
          linarith
        have h43_40 : ((m : ℝ) / (2 * (δ : ℝ))) ^ ((1 : ℝ) / 40) < ((5 : ℝ) / 4) ^ ((4 : ℝ) / 5) := by
          have h1 : ((m : ℝ) / (2 * (δ : ℝ))) ^ ((1 : ℝ) / 40) ≤ ((4 : ℝ) / 3) ^ ((1 : ℝ) / 40) :=
            Real.rpow_le_rpow (by positivity) hratio_le (by norm_num)
          have h2 : ((4 : ℝ) / 3) ^ ((1 : ℝ) / 40) < ((5 : ℝ) / 4) ^ ((4 : ℝ) / 5) := by
            have hp40 : (((4 : ℝ) / 3) ^ ((1 : ℝ) / 40)) ^ 40 <
                (((5 : ℝ) / 4) ^ ((4 : ℝ) / 5)) ^ 40 := by
              rw [← Real.rpow_natCast _ 40, ← Real.rpow_natCast _ 40,
                ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
              norm_num
            exact lt_of_pow_lt_pow_left₀ 40 (by positivity) hp40
          exact h1.trans_lt h2
        have h54_le : ((5 : ℝ) / 4) ^ ((4 : ℝ) / 5) ≤ (((δ : ℝ) + 2) / 4) ^ ((4 : ℝ) / 5) :=
          Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
        exact (hexp_le_40.trans_lt h43_40).trans_le h54_le
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm_even_bd)]
      have hm_int : 2 * δ + 3 ≤ m := by omega
      have hm_intR : 2 * (δ : ℝ) + 3 ≤ (m : ℝ) := by
        have : ((2 * δ + 3 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_int
        push_cast at this; exact this
      have hbase_gt :
          Real.exp (jhaThangaduraiEtaEnvelope m δ) <
            min ((17 : ℝ) / 10) (((m : ℝ) / (2 * (δ : ℝ) + 2)) ^ ((4 : ℝ) / 5)) := by
        refine lt_min (hexp_le_32.trans_lt (by norm_num)) (hexp_le_40.trans_lt ?_)
        have hden2 : (0 : ℝ) < 2 * (δ : ℝ) + 2 := by linarith
        have hp40 : (((m : ℝ) / (2 * (δ : ℝ))) ^ ((1 : ℝ) / 40)) ^ 40 <
            (((m : ℝ) / (2 * (δ : ℝ) + 2)) ^ ((4 : ℝ) / 5)) ^ 40 := by
          rw [← Real.rpow_natCast _ 40, ← Real.rpow_natCast _ 40,
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
          have h1 : (1 : ℝ) / 40 * (40 : ℕ) = (1 : ℕ) := by norm_num
          have h2 : (4 : ℝ) / 5 * (40 : ℕ) = (32 : ℕ) := by norm_num
          rw [h1, h2, Real.rpow_natCast, Real.rpow_natCast, pow_one, div_pow,
            div_lt_div_iff₀ h2δ_pos (pow_pos hden2 32)]
          have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
          suffices h31 : (2 * (δ : ℝ) + 2) ^ 32 < (m : ℝ) ^ 31 * (2 * (δ : ℝ)) by
            have hmul_m := mul_lt_mul_of_pos_left h31 hm_pos
            have hrw : (m : ℝ) * ((m : ℝ) ^ 31 * (2 * (δ : ℝ))) =
                (m : ℝ) ^ 32 * (2 * (δ : ℝ)) := by ring
            rwa [hrw] at hmul_m
          have hm31_ge : (2 * (δ : ℝ) + 3) ^ 31 ≤ (m : ℝ) ^ 31 :=
            pow_le_pow_left₀ (by linarith) hm_intR 31
          have hx_ge : (-2 : ℝ) ≤ (1 : ℝ) / (2 * (δ : ℝ) + 2) := by
            have hnn : (0 : ℝ) ≤ (1 : ℝ) / (2 * (δ : ℝ) + 2) := by positivity
            linarith
          have hbern : 1 + 31 * ((1 : ℝ) / (2 * (δ : ℝ) + 2)) ≤
              (1 + (1 : ℝ) / (2 * (δ : ℝ) + 2)) ^ 31 :=
            one_add_mul_le_pow hx_ge 31
          have h1add : 1 + (1 : ℝ) / (2 * (δ : ℝ) + 2) =
              (2 * (δ : ℝ) + 3) / (2 * (δ : ℝ) + 2) := by
            field_simp [hden2.ne']; ring
          rw [h1add, div_pow, le_div_iff₀ (pow_pos hden2 31)] at hbern
          have hlin_gt : (2 * (δ : ℝ) + 2) ^ 32 <
              ((1 + 31 * ((1 : ℝ) / (2 * (δ : ℝ) + 2))) * (2 * (δ : ℝ) + 2) ^ 31) *
                (2 * (δ : ℝ)) := by
            have hsimp : (1 + 31 * ((1 : ℝ) / (2 * (δ : ℝ) + 2))) * (2 * (δ : ℝ) + 2) =
                2 * (δ : ℝ) + 33 := by
              field_simp [hden2.ne']; ring
            have hrw : ((1 + 31 * ((1 : ℝ) / (2 * (δ : ℝ) + 2))) * (2 * (δ : ℝ) + 2) ^ 31) *
                (2 * (δ : ℝ)) =
                (2 * (δ : ℝ) + 2) ^ 30 * ((2 * (δ : ℝ) + 33) * (2 * (δ : ℝ))) := by
              calc
                ((1 + 31 * ((1 : ℝ) / (2 * (δ : ℝ) + 2))) * (2 * (δ : ℝ) + 2) ^ 31) *
                    (2 * (δ : ℝ))
                    = (2 * (δ : ℝ) + 2) ^ 30 *
                        (((1 + 31 * ((1 : ℝ) / (2 * (δ : ℝ) + 2))) * (2 * (δ : ℝ) + 2)) *
                          (2 * (δ : ℝ))) := by ring
                _ = (2 * (δ : ℝ) + 2) ^ 30 * ((2 * (δ : ℝ) + 33) * (2 * (δ : ℝ))) := by
                      rw [hsimp]
            have hlhs : (2 * (δ : ℝ) + 2) ^ 32 =
                (2 * (δ : ℝ) + 2) ^ 30 * (2 * (δ : ℝ) + 2) ^ 2 := by ring
            rw [hlhs, hrw]
            refine mul_lt_mul_of_pos_left ?_ (pow_pos hden2 30)
            nlinarith
          exact hlin_gt.trans_le
            (mul_le_mul_of_nonneg_right (hbern.trans hm31_ge) h2δ_pos.le)
        exact lt_of_pow_lt_pow_left₀ 40 (by positivity) hp40
      split_ifs
      · exact hbase_gt.trans_le (le_max_left _ _)
      · exact hbase_gt

end TruthMines.LehmerMahlerThueAndBiluFreeBounds
