import TruthMines.LittlewoodConjecture.Step3CertificateData
import TruthMines.LittlewoodConjecture.SternBrocotAndExactTwoFifthsSupremum
import TruthMines.LittlewoodConjecture.MultiplicativeDirichletSpectrum

/-!
# Odd-Fibonacci Step-3 (`5 / 13`) Uniform Littlewood Bound and Sharpened Dirichlet Spectrum

This module establishes the step-3 (`r = 3`) exact global finite-scale supremum `5 / 13` across
`Q ≥ 5` and the resulting improved upper bound `[0, 5 / 13]` for the multiplicative Dirichlet
spectrum `𝕊_UL` (Schleischitz, `arXiv:2603.12611v1`, Section 10.1, Problem 4):

1. **Exact Global Finite-Scale Supremum Across `Q ≥ 5`**:
   For every `Q ≥ 5` and `(x, y) ∈ ℝ²`,
   `F_Q(x, y) ≤ (5 / 13) · Q / (⌊Q⌋ + 1) < 5 / 13`,
   and for `12 ≤ Q < 13`, `F_Q(1 / 13, 5 / 13) = (5 / 169) · Q`, approaching `5 / 13` as `Q → 13⁻`.
2. **Improved Asymptotic Constant and Empty Superlevel Sets**:
   For every `(x, y) ∈ ℝ²`, `L(x, y) ≤ 5 / 13 < 2 / 5`, so `E_c = ∅` for all `c > 5 / 13` and
   `A_Q(c) = ∅` for all `Q ≥ 5` and `c ≥ 5 / 13`.
3. **Sharpened Multiplicative Dirichlet Spectrum Sandwich (`85.31%` Gap Reduction)**:
   `[0, 2 / (3 + √5)] ⊆ 𝕊_UL ⊆ [0, 5 / 13]` and `2 / 5 ∉ 𝕊_UL`.
-/

set_option autoImplicit false

namespace TruthMines.LittlewoodConjecture

section PureKernelSoundnessHelpers

private lemma natAbsDiff_cast (a b : ℕ) :
    ((natAbsDiff a b : ℕ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  unfold natAbsDiff
  by_cases h : a ≤ b
  · have hb : Nat.ble a b = true := Nat.ble_eq.mpr h
    rw [hb]
    simp only [↓reduceIte, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    ring
  · have hb : Nat.ble a b = false := by
      cases h' : Nat.ble a b
      · rfl
      · exact absurd (Nat.ble_eq.mp h') h
    have hlt : b ≤ a := Nat.le_of_not_ge h
    rw [hb]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_sub hlt,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlt))]

private lemma maxNat_eq_max (a b : ℕ) :
    ((maxNat a b : ℕ) : ℝ) = max (a : ℝ) (b : ℝ) := by
  unfold maxNat
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h]; simp only [↓reduceIte, max_eq_right (Nat.cast_le.mpr h)]
  · have hb : Nat.ble a b = false := by
      cases h' : Nat.ble a b
      · rfl
      · exact absurd (Nat.ble_eq.mp h') h
    rw [hb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (max_eq_left (Nat.cast_le.mpr (Nat.le_of_not_ge h))).symm

private lemma minNat_eq_min (a b : ℕ) :
    ((minNat a b : ℕ) : ℝ) = min (a : ℝ) (b : ℝ) := by
  unfold minNat
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h]; simp only [↓reduceIte, min_eq_left (Nat.cast_le.mpr h)]
  · have hb : Nat.ble a b = false := by
      cases h' : Nat.ble a b
      · rfl
      · exact absurd (Nat.ble_eq.mp h') h
    rw [hb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (min_eq_right (Nat.cast_le.mpr (Nat.le_of_not_ge h))).symm

private lemma ble_true_le {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.ble_eq.mp h

private lemma peel_guard {c e : Bool}
    (h : (if (!c) = true then false else e) = true) :
    c = true ∧ e = true := by
  cases c
  · exact absurd h Bool.false_ne_true
  · exact ⟨rfl, h⟩

private lemma ite_true_eq_then {α : Type*} {c : Bool} {t e : α} (hc : c = true) :
    (if c = true then t else e) = t := by
  rw [hc]; rfl

private lemma ite_false_eq_else {α : Type*} {c : Bool} {t e : α} (hc : ¬ c = true) :
    (if c = true then t else e) = e := by
  cases c
  · rfl
  · exact absurd rfl hc

private lemma coprime_mod_pair_false (a b p : ℕ) (hp : 1 < p) (hcop : Nat.Coprime a b) :
    (Nat.beq (a % p) 0 && Nat.beq (b % p) 0) = false := by
  cases ha : Nat.beq (a % p) 0
  · rfl
  · cases hb : Nat.beq (b % p) 0
    · rfl
    · exfalso
      have ha0 : a % p = 0 := Nat.beq_eq.mp ha
      have hb0 : b % p = 0 := Nat.beq_eq.mp hb
      have hpdvd : p ∣ Nat.gcd a b :=
        Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha0) (Nat.dvd_of_mod_eq_zero hb0)
      rw [hcop] at hpdvd
      exact absurd (Nat.le_of_dvd zero_lt_one hpdvd) (by omega)

private lemma coprime_hasCommonPrime27_false {a b : ℕ}
    (hcop : Nat.Coprime a b) : hasCommonPrime27 a b = false := by
  unfold hasCommonPrime27
  rw [coprime_mod_pair_false a b 2 (by decide) hcop,
      coprime_mod_pair_false a b 3 (by decide) hcop,
      coprime_mod_pair_false a b 5 (by decide) hcop,
      coprime_mod_pair_false a b 7 (by decide) hcop,
      coprime_mod_pair_false a b 11 (by decide) hcop,
      coprime_mod_pair_false a b 13 (by decide) hcop]
  rfl

private lemma orderedSternBrocotBracket_coprime {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    Nat.Coprime (orderedSternBrocotBracket N hN x).q1
      (orderedSternBrocotBracket N hN x).q2 := by
  set R := rawSternBrocotBracket N (by omega) x
  have hcopR : Nat.Coprime R.qMinus R.qPlus := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have huni : (R.pPlus : ℤ) * (R.qMinus : ℤ) - (R.pMinus : ℤ) * (R.qPlus : ℤ) = 1 :=
      R.hunimod
    have hg : ((Nat.gcd R.qMinus R.qPlus : ℕ) : ℤ) ∣ 1 := by
      have hg1 : ((Nat.gcd R.qMinus R.qPlus : ℕ) : ℤ) ∣ (R.qMinus : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
      have hg2 : ((Nat.gcd R.qMinus R.qPlus : ℕ) : ℤ) ∣ (R.qPlus : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
      rw [← huni]
      exact dvd_sub (dvd_mul_of_dvd_right hg1 _) (dvd_mul_of_dvd_right hg2 _)
    have hle : Nat.gcd R.qMinus R.qPlus ≤ 1 := by
      have := Int.natAbs_le_of_dvd_ne_zero hg one_ne_zero
      simpa using this
    have hpos : 0 < Nat.gcd R.qMinus R.qPlus :=
      Nat.gcd_pos_of_pos_left _ R.hqMinus_pos
    omega
  change Nat.Coprime (orderedSternBrocotBracketOfRaw hN R).q1
    (orderedSternBrocotBracketOfRaw hN R).q2
  unfold orderedSternBrocotBracketOfRaw
  dsimp only
  split_ifs with hlt
  · exact hcopR
  · exact hcopR.symm

private lemma mem_rangeAsc {s k x : ℕ} (hs : s ≤ x) (hx : x < s + k) :
    x ∈ rangeAsc s k := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    simp only [rangeAsc, List.mem_cons]
    by_cases hxs : x = s
    · left; exact hxs
    · right; exact ih (by omega) (by omega)

private lemma has_nearestIntDist_shift (y : ℝ) :
    ∃ y0 : ℝ, 0 ≤ y0 ∧ y0 ≤ 1 / 2 ∧
      ∀ (a : ℤ), nearestIntDist ((a : ℝ) * y) = nearestIntDist ((a : ℝ) * y0) := by
  let k : ℤ := round y
  let r : ℝ := y - (k : ℝ)
  have hr_abs : |r| ≤ 1 / 2 := abs_sub_round y
  rcases le_total 0 r with hr0 | hr0
  · refine ⟨r, hr0, by linarith [abs_le.mp hr_abs], ?_⟩
    intro a
    have hmod : (a : ℝ) * y = (a : ℝ) * r + ((a * k : ℤ) : ℝ) := by
      dsimp [r]; push_cast; ring
    rw [hmod, nearestIntDist_add_int]
  · refine ⟨-r, by linarith, by linarith [abs_le.mp hr_abs], ?_⟩
    intro a
    have hmod : (a : ℝ) * y = -((a : ℝ) * (-r)) + ((a * k : ℤ) : ℝ) := by
      dsimp [r]; push_cast; ring
    rw [hmod, nearestIntDist_add_int, nearestIntDist_neg]

end PureKernelSoundnessHelpers

section FiniteScale1DSoundness

private lemma harmonic_bound_of_upper {N : ℕ} {x y : ℝ}
    (B : OrderedSternBrocotBracket N x) (aM bM aP bP : ℕ)
    (hdM1 : 1 ≤ (bM : ℤ) * (B.q1 : ℤ) - (aM : ℤ) * (B.q2 : ℤ))
    (hdMN : (bM : ℤ) * (B.q1 : ℤ) - (aM : ℤ) * (B.q2 : ℤ) ≤ N)
    (hdP1 : 1 ≤ (aP : ℤ) * (B.q2 : ℤ) - (bP : ℤ) * (B.q1 : ℤ))
    (hdPN : (aP : ℤ) * (B.q2 : ℤ) - (bP : ℤ) * (B.q1 : ℤ) ≤ N)
    {uM uP : ℝ}
    (huM : nearestIntDist ((aM : ℝ) * ((B.q2 : ℝ) * y) + (bM : ℝ) * (-(B.q1 : ℝ) * y)) ≤ uM)
    (huP : nearestIntDist ((aP : ℝ) * ((B.q2 : ℝ) * y) + (bP : ℝ) * (-(B.q1 : ℝ) * y)) ≤ uP)
    (hΔ : 0 ≤ (aP : ℝ) * (bM : ℝ) - (aM : ℝ) * (bP : ℝ)) :
    ((((aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ)) * uP +
      ((bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ)) * uM) *
      uniformLittlewoodMinNat N x y) ≤
    ((aP : ℝ) * (bM : ℝ) - (aM : ℝ) * (bP : ℝ)) * uM * uP := by
  have hharm := B.harmonic_ray_elimination y aM bM aP bP hdM1 hdMN hdP1 hdPN
  set Ym := nearestIntDist ((aM : ℝ) * ((B.q2 : ℝ) * y) + (bM : ℝ) * (-(B.q1 : ℝ) * y))
  set Yp := nearestIntDist ((aP : ℝ) * ((B.q2 : ℝ) * y) + (bP : ℝ) * (-(B.q1 : ℝ) * y))
  set dM : ℝ := (bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ)
  set dP : ℝ := (aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ)
  set Δ : ℝ := (aP : ℝ) * (bM : ℝ) - (aM : ℝ) * (bP : ℝ)
  set V : ℝ := uniformLittlewoodMinNat N x y
  have hdM_pos : 0 < dM := by
    have h1 : (1 : ℝ) ≤ dM := by dsimp [dM]; exact_mod_cast hdM1
    linarith
  have hdP_pos : 0 < dP := by
    have h1 : (1 : ℝ) ≤ dP := by dsimp [dP]; exact_mod_cast hdP1
    linarith
  have hYm0 : 0 ≤ Ym := nearestIntDist_nonneg _
  have hYp0 : 0 ≤ Yp := nearestIntDist_nonneg _
  have huM0 : 0 ≤ uM := le_trans hYm0 huM
  have huP0 : 0 ≤ uP := le_trans hYp0 huP
  have hV0 : 0 ≤ V := uniformLittlewoodMinNat_nonneg N x y
  by_cases hYm_zero : Ym = 0
  · have hV_zero : V = 0 := by
      have habsM1 : 1 ≤ Int.natAbs ((aM : ℤ) * (B.q2 : ℤ) - (bM : ℤ) * (B.q1 : ℤ)) := by omega
      have habsMN : Int.natAbs ((aM : ℤ) * (B.q2 : ℤ) - (bM : ℤ) * (B.q1 : ℤ)) ≤ N := by omega
      have hVM := B.min_le_lattice y aM bM habsM1 habsMN
      change V ≤ ((aM : ℝ) * B.α2 + (bM : ℝ) * B.α1) * Ym at hVM
      rw [hYm_zero, mul_zero] at hVM
      exact le_antisymm hVM hV0
    rw [hV_zero, mul_zero]
    exact mul_nonneg (mul_nonneg hΔ huM0) huP0
  · by_cases hYp_zero : Yp = 0
    · have hV_zero : V = 0 := by
        have habsP1 : 1 ≤ Int.natAbs ((aP : ℤ) * (B.q2 : ℤ) - (bP : ℤ) * (B.q1 : ℤ)) := by omega
        have habsPN : Int.natAbs ((aP : ℤ) * (B.q2 : ℤ) - (bP : ℤ) * (B.q1 : ℤ)) ≤ N := by omega
        have hVP := B.min_le_lattice y aP bP habsP1 habsPN
        change V ≤ ((aP : ℝ) * B.α2 + (bP : ℝ) * B.α1) * Yp at hVP
        rw [hYp_zero, mul_zero] at hVP
        exact le_antisymm hVP hV0
      rw [hV_zero, mul_zero]
      exact mul_nonneg (mul_nonneg hΔ huM0) huP0
    · have hYm_pos : 0 < Ym := lt_of_le_of_ne hYm0 (Ne.symm hYm_zero)
      have hYp_pos : 0 < Yp := lt_of_le_of_ne hYp0 (Ne.symm hYp_zero)
      have hstep1 : (Ym * Yp) * ((dP * uP + dM * uM) * V) ≤
          (uM * uP) * ((dP * Yp + dM * Ym) * V) := by
        have hdiff : (uM * uP) * ((dP * Yp + dM * Ym) * V) -
            (Ym * Yp) * ((dP * uP + dM * uM) * V) =
            dP * uP * Yp * (uM - Ym) * V + dM * uM * Ym * (uP - Yp) * V := by ring
        have huM_sub : 0 ≤ uM - Ym := sub_nonneg.mpr huM
        have huP_sub : 0 ≤ uP - Yp := sub_nonneg.mpr huP
        have ha : 0 ≤ dP * uP * Yp * (uM - Ym) * V := by positivity
        have hb : 0 ≤ dM * uM * Ym * (uP - Yp) * V := by positivity
        linarith
      have hstep2 : (uM * uP) * ((dP * Yp + dM * Ym) * V) ≤ (uM * uP) * (Δ * Ym * Yp) :=
        mul_le_mul_of_nonneg_left hharm (mul_nonneg huM0 huP0)
      have hmul : (Ym * Yp) * ((dP * uP + dM * uM) * V) ≤ (Ym * Yp) * (Δ * uM * uP) := by
        linarith [show (uM * uP) * (Δ * Ym * Yp) = (Ym * Yp) * (Δ * uM * uP) by ring]
      exact le_of_mul_le_mul_left hmul (mul_pos hYm_pos hYp_pos)

private lemma check1DLeaf_u_bound {y0 : ℝ} {yL yR : ℕ}
    (hyL : (yL : ℝ) ≤ (scaleY : ℝ) * y0) (hyR : (scaleY : ℝ) * y0 ≤ (yR : ℝ))
    (d m : ℕ) :
    nearestIntDist ((d : ℝ) * y0) ≤
      ((maxNat (natAbsDiff (d * yL) (scaleY * m)) (natAbsDiff (d * yR) (scaleY * m)) : ℕ) : ℝ) /
        (scaleY : ℝ) := by
  have hscY : (0 : ℝ) < scaleY := by unfold scaleY; norm_num
  have hnd := nearestIntDist_le_abs_sub_int ((d : ℝ) * y0) (m : ℤ)
  rw [Int.cast_natCast] at hnd
  have hlin : (scaleY : ℝ) * |(d : ℝ) * y0 - (m : ℝ)| =
      |(d : ℝ) * ((scaleY : ℝ) * y0) - (scaleY : ℝ) * (m : ℝ)| := by
    have h1 : (d : ℝ) * ((scaleY : ℝ) * y0) - (scaleY : ℝ) * (m : ℝ) =
        (scaleY : ℝ) * ((d : ℝ) * y0 - (m : ℝ)) := by ring
    rw [h1, abs_mul, abs_of_pos hscY]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hlo : (d : ℝ) * (yL : ℝ) - (scaleY : ℝ) * (m : ℝ) ≤
      (d : ℝ) * ((scaleY : ℝ) * y0) - (scaleY : ℝ) * (m : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hyL hd0]
  have hhi : (d : ℝ) * ((scaleY : ℝ) * y0) - (scaleY : ℝ) * (m : ℝ) ≤
      (d : ℝ) * (yR : ℝ) - (scaleY : ℝ) * (m : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hyR hd0]
  have habs : |(d : ℝ) * ((scaleY : ℝ) * y0) - (scaleY : ℝ) * (m : ℝ)| ≤
      max |(d : ℝ) * (yL : ℝ) - (scaleY : ℝ) * (m : ℝ)|
          |(d : ℝ) * (yR : ℝ) - (scaleY : ℝ) * (m : ℝ)| := by
    rw [abs_le]
    constructor
    · have h1 := neg_abs_le ((d : ℝ) * (yL : ℝ) - (scaleY : ℝ) * (m : ℝ))
      have h2 := le_max_left |(d : ℝ) * (yL : ℝ) - (scaleY : ℝ) * (m : ℝ)|
        |(d : ℝ) * (yR : ℝ) - (scaleY : ℝ) * (m : ℝ)|
      linarith
    · have h1 := le_abs_self ((d : ℝ) * (yR : ℝ) - (scaleY : ℝ) * (m : ℝ))
      have h2 := le_max_right |(d : ℝ) * (yL : ℝ) - (scaleY : ℝ) * (m : ℝ)|
        |(d : ℝ) * (yR : ℝ) - (scaleY : ℝ) * (m : ℝ)|
      linarith
  have hu_eq : ((maxNat (natAbsDiff (d * yL) (scaleY * m))
      (natAbsDiff (d * yR) (scaleY * m)) : ℕ) : ℝ) =
      max |(d : ℝ) * (yL : ℝ) - (scaleY : ℝ) * (m : ℝ)|
          |(d : ℝ) * (yR : ℝ) - (scaleY : ℝ) * (m : ℝ)| := by
    rw [maxNat_eq_max, natAbsDiff_cast, natAbsDiff_cast]; push_cast; rfl
  exact hnd.trans ((le_div_iff₀ hscY).mpr (by rw [mul_comm, hlin, hu_eq]; exact habs))

private lemma check1DLeaf_tag0_finish {N : ℕ} {x y0 : ℝ} (B : OrderedSternBrocotBracket N x)
    (aM bM aP bP dM dP delta uM uP : ℕ)
    (hdM1_z : 1 ≤ (bM : ℤ) * (B.q1 : ℤ) - (aM : ℤ) * (B.q2 : ℤ))
    (hdMN_z : (bM : ℤ) * (B.q1 : ℤ) - (aM : ℤ) * (B.q2 : ℤ) ≤ N)
    (hdP1_z : 1 ≤ (aP : ℤ) * (B.q2 : ℤ) - (bP : ℤ) * (B.q1 : ℤ))
    (hdPN_z : (aP : ℤ) * (B.q2 : ℤ) - (bP : ℤ) * (B.q1 : ℤ) ≤ N)
    (hdM_cast : (dM : ℝ) = (bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ))
    (hdP_cast : (dP : ℝ) = (aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ))
    (hdelta_cast : (delta : ℝ) = (aP : ℝ) * (bM : ℝ) - (aM : ℝ) * (bP : ℝ))
    (huM_bound : nearestIntDist ((aM : ℝ) * ((B.q2 : ℝ) * y0) + (bM : ℝ) * (-(B.q1 : ℝ) * y0)) ≤
      (uM : ℝ) / (scaleY : ℝ))
    (huP_bound : nearestIntDist ((aP : ℝ) * ((B.q2 : ℝ) * y0) + (bP : ℝ) * (-(B.q1 : ℝ) * y0)) ≤
      (uP : ℝ) / (scaleY : ℝ))
    (hcert : 13 * (N + 1) * delta * uM * uP ≤ 5 * scaleY * (dP * uP + dM * uM)) :
    13 * ((N : ℝ) + 1) * uniformLittlewoodMinNat N x y0 ≤ 5 := by
  have hscY : (0 : ℝ) < scaleY := by unfold scaleY; norm_num
  have hharm := harmonic_bound_of_upper B aM bM aP bP hdM1_z hdMN_z hdP1_z hdPN_z
    huM_bound huP_bound (by rw [← hdelta_cast]; exact Nat.cast_nonneg delta)
  rw [← hdP_cast, ← hdM_cast, ← hdelta_cast] at hharm
  have hcertR : 13 * ((N : ℝ) + 1) * (delta : ℝ) * (uM : ℝ) * (uP : ℝ) ≤
      5 * (scaleY : ℝ) * ((dP : ℝ) * (uP : ℝ) + (dM : ℝ) * (uM : ℝ)) := by
    exact_mod_cast hcert
  by_cases h0 : (dP : ℝ) * (uP : ℝ) + (dM : ℝ) * (uM : ℝ) = 0
  · have huM0 : (uM : ℝ) = 0 := by
      have hdM_pos : (0 : ℝ) < dM := by rw [hdM_cast]; exact_mod_cast hdM1_z
      have h1 : 0 ≤ (dP : ℝ) * (uP : ℝ) := mul_nonneg (Nat.cast_nonneg dP) (Nat.cast_nonneg uP)
      have h2 : 0 ≤ (dM : ℝ) * (uM : ℝ) := mul_nonneg (Nat.cast_nonneg dM) (Nat.cast_nonneg uM)
      have hdm0 : (dM : ℝ) * (uM : ℝ) = 0 := by linarith
      exact (mul_eq_zero.mp hdm0).resolve_left hdM_pos.ne'
    have hYm_zero : nearestIntDist ((aM : ℝ) * ((B.q2 : ℝ) * y0) + (bM : ℝ) * (-(B.q1 : ℝ) * y0)) = 0 := by
      rw [huM0, zero_div] at huM_bound
      exact le_antisymm huM_bound (nearestIntDist_nonneg _)
    have habsM1 : 1 ≤ Int.natAbs ((aM : ℤ) * (B.q2 : ℤ) - (bM : ℤ) * (B.q1 : ℤ)) := by omega
    have habsMN : Int.natAbs ((aM : ℤ) * (B.q2 : ℤ) - (bM : ℤ) * (B.q1 : ℤ)) ≤ N := by omega
    have hVM := B.min_le_lattice y0 aM bM habsM1 habsMN
    rw [hYm_zero, mul_zero] at hVM
    have hV0 : uniformLittlewoodMinNat N x y0 = 0 :=
      le_antisymm hVM (uniformLittlewoodMinNat_nonneg N x y0)
    rw [hV0, mul_zero]; norm_num
  · have hden_nonneg : 0 ≤ (dP : ℝ) * (uP : ℝ) + (dM : ℝ) * (uM : ℝ) :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg dP) (Nat.cast_nonneg uP))
        (mul_nonneg (Nat.cast_nonneg dM) (Nat.cast_nonneg uM))
    have hden_pos : 0 < (dP : ℝ) * (uP : ℝ) + (dM : ℝ) * (uM : ℝ) :=
      lt_of_le_of_ne hden_nonneg (Ne.symm h0)
    have hharm_sc : (scaleY : ℝ) * (((dP : ℝ) * (uP : ℝ) + (dM : ℝ) * (uM : ℝ)) *
        uniformLittlewoodMinNat N x y0) ≤ (delta : ℝ) * (uM : ℝ) * (uP : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hharm (sq_nonneg (scaleY : ℝ))
      have hl : (scaleY : ℝ) ^ 2 *
          (((dP : ℝ) * ((uP : ℝ) / (scaleY : ℝ)) + (dM : ℝ) * ((uM : ℝ) / (scaleY : ℝ))) *
            uniformLittlewoodMinNat N x y0) =
          (scaleY : ℝ) * (((dP : ℝ) * (uP : ℝ) + (dM : ℝ) * (uM : ℝ)) *
            uniformLittlewoodMinNat N x y0) := by
        field_simp [hscY.ne']
      have hr : (scaleY : ℝ) ^ 2 * ((delta : ℝ) * ((uM : ℝ) / (scaleY : ℝ)) *
          ((uP : ℝ) / (scaleY : ℝ))) = (delta : ℝ) * (uM : ℝ) * (uP : ℝ) := by
        field_simp [hscY.ne']
      linarith
    have h13 : (scaleY : ℝ) * (((dP : ℝ) * (uP : ℝ) + (dM : ℝ) * (uM : ℝ)) *
        (13 * ((N : ℝ) + 1) * uniformLittlewoodMinNat N x y0)) ≤
        (scaleY : ℝ) * (((dP : ℝ) * (uP : ℝ) + (dM : ℝ) * (uM : ℝ)) * 5) := by
      have hN0 : 0 ≤ 13 * ((N : ℝ) + 1) := by positivity
      have hstep := mul_le_mul_of_nonneg_left hharm_sc hN0
      linarith
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h13 hscY) hden_pos

private lemma signed_linear_dist_le {y0 : ℝ} {yL yR : ℕ}
    (hyL : (yL : ℝ) ≤ (scaleY : ℝ) * y0) (hyR : (scaleY : ℝ) * y0 ≤ (yR : ℝ))
    (s d m : ℕ)
    (hok : (if Nat.beq s 0 then Nat.ble (scaleY * m) (d * yL) else Nat.ble (d * yR) (scaleY * m)) = true) :
    ∃ a b : ℝ,
      (scaleY : ℝ) * nearestIntDist ((d : ℝ) * y0) ≤ a * ((scaleY : ℝ) * y0) + b ∧
      ((if Nat.beq s 0 then d * yL - scaleY * m else scaleY * m - d * yL : ℕ) : ℝ) = a * (yL : ℝ) + b ∧
      ((if Nat.beq s 0 then d * yR - scaleY * m else scaleY * m - d * yR : ℕ) : ℝ) = a * (yR : ℝ) + b := by
  have hscY : (0 : ℝ) < scaleY := by unfold scaleY; norm_num
  have hnd := nearestIntDist_le_abs_sub_int ((d : ℝ) * y0) (m : ℤ)
  rw [Int.cast_natCast] at hnd
  have hlin : (scaleY : ℝ) * |(d : ℝ) * y0 - (m : ℝ)| =
      |(d : ℝ) * ((scaleY : ℝ) * y0) - (scaleY : ℝ) * (m : ℝ)| := by
    have h1 : (d : ℝ) * ((scaleY : ℝ) * y0) - (scaleY : ℝ) * (m : ℝ) =
        (scaleY : ℝ) * ((d : ℝ) * y0 - (m : ℝ)) := by ring
    rw [h1, abs_mul, abs_of_pos hscY]
  have h1 : (scaleY : ℝ) * nearestIntDist ((d : ℝ) * y0) ≤
      |(d : ℝ) * ((scaleY : ℝ) * y0) - (scaleY : ℝ) * (m : ℝ)| := by
    rw [← hlin]; exact mul_le_mul_of_nonneg_left hnd hscY.le
  have hLR : yL ≤ yR := by exact_mod_cast (le_trans hyL hyR)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  by_cases hs : Nat.beq s 0 = true
  · rw [ite_true_eq_then hs] at hok
    have hle : scaleY * m ≤ d * yL := ble_true_le hok
    have hleR_nat : scaleY * m ≤ d * yR := le_trans hle (Nat.mul_le_mul_left d hLR)
    have hleR : (scaleY : ℝ) * (m : ℝ) ≤ (d : ℝ) * (yL : ℝ) := by exact_mod_cast hle
    have hpos : 0 ≤ (d : ℝ) * ((scaleY : ℝ) * y0) - (scaleY : ℝ) * (m : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hyL hd0]
    refine ⟨(d : ℝ), -((scaleY : ℝ) * (m : ℝ)), ?_, ?_, ?_⟩
    · rw [abs_of_nonneg hpos] at h1; linarith
    · rw [ite_true_eq_then hs, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul]; ring
    · rw [ite_true_eq_then hs, Nat.cast_sub hleR_nat, Nat.cast_mul, Nat.cast_mul]; ring
  · rw [ite_false_eq_else hs] at hok
    have hle : d * yR ≤ scaleY * m := ble_true_le hok
    have hleL_nat : d * yL ≤ scaleY * m := le_trans (Nat.mul_le_mul_left d hLR) hle
    have hleR : (d : ℝ) * (yR : ℝ) ≤ (scaleY : ℝ) * (m : ℝ) := by exact_mod_cast hle
    have hnonpos : (d : ℝ) * ((scaleY : ℝ) * y0) - (scaleY : ℝ) * (m : ℝ) ≤ 0 := by
      linarith [mul_le_mul_of_nonneg_left hyR hd0]
    refine ⟨-(d : ℝ), (scaleY : ℝ) * (m : ℝ), ?_, ?_, ?_⟩
    · rw [abs_of_nonpos hnonpos] at h1; linarith
    · rw [ite_false_eq_else hs, Nat.cast_sub hleL_nat, Nat.cast_mul, Nat.cast_mul]; ring
    · rw [ite_false_eq_else hs, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul]; ring

private lemma check1DLeaf_tag1_finish {N : ℕ} {x y0 : ℝ} (B : OrderedSternBrocotBracket N x)
    (aM bM aP bP dM dP delta yL yR sM sP mM mP : ℕ)
    (hyL : (yL : ℝ) ≤ (scaleY : ℝ) * y0) (hyR : (scaleY : ℝ) * y0 ≤ (yR : ℝ))
    (hdM1_z : 1 ≤ (bM : ℤ) * (B.q1 : ℤ) - (aM : ℤ) * (B.q2 : ℤ))
    (hdMN_z : (bM : ℤ) * (B.q1 : ℤ) - (aM : ℤ) * (B.q2 : ℤ) ≤ N)
    (hdP1_z : 1 ≤ (aP : ℤ) * (B.q2 : ℤ) - (bP : ℤ) * (B.q1 : ℤ))
    (hdPN_z : (aP : ℤ) * (B.q2 : ℤ) - (bP : ℤ) * (B.q1 : ℤ) ≤ N)
    (hdM_cast : (dM : ℝ) = (bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ))
    (hdP_cast : (dP : ℝ) = (aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ))
    (hdelta_cast : (delta : ℝ) = (aP : ℝ) * (bM : ℝ) - (aM : ℝ) * (bP : ℝ))
    (hokM : (if Nat.beq sM 0 then Nat.ble (scaleY * mM) (dM * yL) else Nat.ble (dM * yR) (scaleY * mM)) = true)
    (hokP : (if Nat.beq sP 0 then Nat.ble (scaleY * mP) (dP * yL) else Nat.ble (dP * yR) (scaleY * mP)) = true)
    (hcertL : 13 * (N + 1) * delta *
        (dP * (if Nat.beq sM 0 then dM * yL - scaleY * mM else scaleY * mM - dM * yL) +
         dM * (if Nat.beq sP 0 then dP * yL - scaleY * mP else scaleY * mP - dP * yL)) ≤
        5 * scaleY * (dP + dM) * (dP + dM))
    (hcertR : 13 * (N + 1) * delta *
        (dP * (if Nat.beq sM 0 then dM * yR - scaleY * mM else scaleY * mM - dM * yR) +
         dM * (if Nat.beq sP 0 then dP * yR - scaleY * mP else scaleY * mP - dP * yR)) ≤
        5 * scaleY * (dP + dM) * (dP + dM)) :
    13 * ((N : ℝ) + 1) * uniformLittlewoodMinNat N x y0 ≤ 5 := by
  have hscY : (0 : ℝ) < scaleY := by unfold scaleY; norm_num
  have ham := B.am_ray_elimination y0 aM bM aP bP hdM1_z hdMN_z hdP1_z hdPN_z
  rw [← hdP_cast, ← hdM_cast, ← hdelta_cast] at ham
  rcases signed_linear_dist_le hyL hyR sM dM mM hokM with ⟨a_M, b_M, hYm0, hLM, hRM⟩
  rcases signed_linear_dist_le hyL hyR sP dP mP hokP with ⟨a_P, b_P, hYp0, hLP, hRP⟩
  have hYm_le : (scaleY : ℝ) * nearestIntDist ((aM : ℝ) * ((B.q2 : ℝ) * y0) + (bM : ℝ) * (-(B.q1 : ℝ) * y0)) ≤
      a_M * ((scaleY : ℝ) * y0) + b_M := by
    have hid : (aM : ℝ) * ((B.q2 : ℝ) * y0) + (bM : ℝ) * (-(B.q1 : ℝ) * y0) = -((dM : ℝ) * y0) := by
      rw [hdM_cast]; ring
    rw [hid, nearestIntDist_neg]; exact hYm0
  have hYp_le : (scaleY : ℝ) * nearestIntDist ((aP : ℝ) * ((B.q2 : ℝ) * y0) + (bP : ℝ) * (-(B.q1 : ℝ) * y0)) ≤
      a_P * ((scaleY : ℝ) * y0) + b_P := by
    have hid : (aP : ℝ) * ((B.q2 : ℝ) * y0) + (bP : ℝ) * (-(B.q1 : ℝ) * y0) = (dP : ℝ) * y0 := by
      rw [hdP_cast]; ring
    rw [hid]; exact hYp0
  have hvalL : 13 * ((N : ℝ) + 1) * (delta : ℝ) *
      ((dP : ℝ) * (a_M * (yL : ℝ) + b_M) + (dM : ℝ) * (a_P * (yL : ℝ) + b_P)) ≤
      5 * (scaleY : ℝ) * ((dP : ℝ) + (dM : ℝ)) * ((dP : ℝ) + (dM : ℝ)) := by
    rw [← hLM, ← hLP]
    have hc : ((13 * (N + 1) * delta *
        (dP * (if Nat.beq sM 0 then dM * yL - scaleY * mM else scaleY * mM - dM * yL) +
         dM * (if Nat.beq sP 0 then dP * yL - scaleY * mP else scaleY * mP - dP * yL)) : ℕ) : ℝ) ≤
        ((5 * scaleY * (dP + dM) * (dP + dM) : ℕ) : ℝ) := Nat.cast_le.mpr hcertL
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hc
  have hvalR : 13 * ((N : ℝ) + 1) * (delta : ℝ) *
      ((dP : ℝ) * (a_M * (yR : ℝ) + b_M) + (dM : ℝ) * (a_P * (yR : ℝ) + b_P)) ≤
      5 * (scaleY : ℝ) * ((dP : ℝ) + (dM : ℝ)) * ((dP : ℝ) + (dM : ℝ)) := by
    rw [← hRM, ← hRP]
    have hc : ((13 * (N + 1) * delta *
        (dP * (if Nat.beq sM 0 then dM * yR - scaleY * mM else scaleY * mM - dM * yR) +
         dM * (if Nat.beq sP 0 then dP * yR - scaleY * mP else scaleY * mP - dP * yR)) : ℕ) : ℝ) ≤
        ((5 * scaleY * (dP + dM) * (dP + dM) : ℕ) : ℝ) := Nat.cast_le.mpr hcertR
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hc
  have hf_bound : 13 * ((N : ℝ) + 1) * (delta : ℝ) *
      ((dP : ℝ) * (a_M * ((scaleY : ℝ) * y0) + b_M) +
        (dM : ℝ) * (a_P * ((scaleY : ℝ) * y0) + b_P)) ≤
      5 * (scaleY : ℝ) * ((dP : ℝ) + (dM : ℝ)) * ((dP : ℝ) + (dM : ℝ)) := by
    rcases eq_or_lt_of_le (le_trans hyL hyR) with hEq | hLt
    · have hy0_eq : (scaleY : ℝ) * y0 = (yL : ℝ) := le_antisymm (hyR.trans hEq.symm.le) hyL
      rw [hy0_eq]; exact hvalL
    · have hdiff_pos : 0 < (yR : ℝ) - (yL : ℝ) := sub_pos.mpr hLt
      set lam : ℝ := ((scaleY : ℝ) * y0 - (yL : ℝ)) / ((yR : ℝ) - (yL : ℝ))
      have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hyL) hdiff_pos.le
      have hlam1 : 0 ≤ 1 - lam := by
        have : 1 - lam = ((yR : ℝ) - (scaleY : ℝ) * y0) / ((yR : ℝ) - (yL : ℝ)) := by
          dsimp [lam]; field_simp [hdiff_pos.ne']; ring
        rw [this]; exact div_nonneg (sub_nonneg.mpr hyR) hdiff_pos.le
      have hy0_comb : (scaleY : ℝ) * y0 = (1 - lam) * (yL : ℝ) + lam * (yR : ℝ) := by
        dsimp [lam]; field_simp [hdiff_pos.ne']; ring
      have haff : 13 * ((N : ℝ) + 1) * (delta : ℝ) *
          ((dP : ℝ) * (a_M * ((scaleY : ℝ) * y0) + b_M) +
            (dM : ℝ) * (a_P * ((scaleY : ℝ) * y0) + b_P)) =
          (1 - lam) * (13 * ((N : ℝ) + 1) * (delta : ℝ) *
            ((dP : ℝ) * (a_M * (yL : ℝ) + b_M) + (dM : ℝ) * (a_P * (yL : ℝ) + b_P))) +
          lam * (13 * ((N : ℝ) + 1) * (delta : ℝ) *
            ((dP : ℝ) * (a_M * (yR : ℝ) + b_M) + (dM : ℝ) * (a_P * (yR : ℝ) + b_P))) := by
        rw [hy0_comb]; ring
      have hrhs_comb : (1 - lam) * (5 * (scaleY : ℝ) * ((dP : ℝ) + (dM : ℝ)) * ((dP : ℝ) + (dM : ℝ))) +
          lam * (5 * (scaleY : ℝ) * ((dP : ℝ) + (dM : ℝ)) * ((dP : ℝ) + (dM : ℝ))) =
          5 * (scaleY : ℝ) * ((dP : ℝ) + (dM : ℝ)) * ((dP : ℝ) + (dM : ℝ)) := by ring
      linarith [mul_le_mul_of_nonneg_left hvalL hlam1, mul_le_mul_of_nonneg_left hvalR hlam0]
  have hdsum_pos : 0 < (dP : ℝ) + (dM : ℝ) := by
    have hdM_pos : (0 : ℝ) < dM := by rw [hdM_cast]; exact_mod_cast hdM1_z
    have hdP_pos : (0 : ℝ) < dP := by rw [hdP_cast]; exact_mod_cast hdP1_z
    linarith
  have hcomb : (scaleY : ℝ) * ((dP : ℝ) * nearestIntDist ((aM : ℝ) * ((B.q2 : ℝ) * y0) +
      (bM : ℝ) * (-(B.q1 : ℝ) * y0)) +
      (dM : ℝ) * nearestIntDist ((aP : ℝ) * ((B.q2 : ℝ) * y0) +
      (bP : ℝ) * (-(B.q1 : ℝ) * y0))) ≤
      (dP : ℝ) * (a_M * ((scaleY : ℝ) * y0) + b_M) +
        (dM : ℝ) * (a_P * ((scaleY : ℝ) * y0) + b_P) := by
    linarith [mul_le_mul_of_nonneg_left hYm_le (Nat.cast_nonneg dP),
      mul_le_mul_of_nonneg_left hYp_le (Nat.cast_nonneg dM)]
  have h1 : (scaleY : ℝ) * (((dP : ℝ) + (dM : ℝ)) ^ 2 * uniformLittlewoodMinNat N x y0) ≤
      (delta : ℝ) * ((dP : ℝ) * (a_M * ((scaleY : ℝ) * y0) + b_M) +
        (dM : ℝ) * (a_P * ((scaleY : ℝ) * y0) + b_P)) := by
    have hstep1 := mul_le_mul_of_nonneg_left ham hscY.le
    have hstep2 := mul_le_mul_of_nonneg_left hcomb (Nat.cast_nonneg delta)
    linarith
  have h2 : (scaleY : ℝ) * (((dP : ℝ) + (dM : ℝ)) ^ 2 *
      (13 * ((N : ℝ) + 1) * uniformLittlewoodMinNat N x y0)) ≤
      (scaleY : ℝ) * (((dP : ℝ) + (dM : ℝ)) ^ 2 * 5) := by
    have hstep := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 13 * ((N : ℝ) + 1) by positivity)
    linarith
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h2 hscY) (sq_pos_of_pos hdsum_pos)

private lemma check1DLeaf_sound {N : ℕ} {x : ℝ} (B : OrderedSternBrocotBracket N x)
    {y0 : ℝ} {yL yR w : ℕ}
    (hyL : (yL : ℝ) ≤ (scaleY : ℝ) * y0) (hyR : (scaleY : ℝ) * y0 ≤ (yR : ℝ))
    (hok : check1DLeaf N B.q1 B.q2 yL yR w = true) :
    13 * ((N : ℝ) + 1) * uniformLittlewoodMinNat N x y0 ≤ 5 := by
  unfold check1DLeaf at hok
  dsimp only at hok
  set tag := w % 4
  set aM := (w / 4) % 16
  set bM := (w / 64) % 16
  set aP := (w / 1024) % 16
  set bP := (w / 16384) % 16
  rcases peel_guard hok with ⟨hc1, hok⟩
  have haM1 : aM * B.q2 + 1 ≤ bM * B.q1 := ble_true_le hc1
  set dM := bM * B.q1 - aM * B.q2
  rcases peel_guard hok with ⟨hc2, hok⟩
  have hdMN : dM ≤ N := ble_true_le hc2
  rcases peel_guard hok with ⟨hc3, hok⟩
  have haP1 : bP * B.q1 + 1 ≤ aP * B.q2 := ble_true_le hc3
  set dP := aP * B.q2 - bP * B.q1
  rcases peel_guard hok with ⟨hc4, hok⟩
  have hdPN : dP ≤ N := ble_true_le hc4
  rcases peel_guard hok with ⟨hc5, hok⟩
  have hΔ1 : aM * bP + 1 ≤ aP * bM := ble_true_le hc5
  set delta := aP * bM - aM * bP
  have hdM1_z : 1 ≤ (bM : ℤ) * (B.q1 : ℤ) - (aM : ℤ) * (B.q2 : ℤ) := by omega
  have hdMN_z : (bM : ℤ) * (B.q1 : ℤ) - (aM : ℤ) * (B.q2 : ℤ) ≤ N := by omega
  have hdP1_z : 1 ≤ (aP : ℤ) * (B.q2 : ℤ) - (bP : ℤ) * (B.q1 : ℤ) := by omega
  have hdPN_z : (aP : ℤ) * (B.q2 : ℤ) - (bP : ℤ) * (B.q1 : ℤ) ≤ N := by omega
  have hdM_cast : (dM : ℝ) = (bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ) := by
    dsimp [dM]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hdP_cast : (dP : ℝ) = (aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ) := by
    dsimp [dP]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hdelta_cast : (delta : ℝ) = (aP : ℝ) * (bM : ℝ) - (aM : ℝ) * (bP : ℝ) := by
    dsimp [delta]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  by_cases htag0 : Nat.beq tag 0 = true
  · rw [ite_true_eq_then htag0] at hok
    set mM := (w / 262144) % 128
    set mP := (w / 33554432) % 128
    have huM : nearestIntDist ((aM : ℝ) * ((B.q2 : ℝ) * y0) + (bM : ℝ) * (-(B.q1 : ℝ) * y0)) ≤
        ((maxNat (natAbsDiff (dM * yL) (scaleY * mM)) (natAbsDiff (dM * yR) (scaleY * mM)) : ℕ) : ℝ) /
          (scaleY : ℝ) := by
      have hid : (aM : ℝ) * ((B.q2 : ℝ) * y0) + (bM : ℝ) * (-(B.q1 : ℝ) * y0) = -((dM : ℝ) * y0) := by
        rw [hdM_cast]; ring
      rw [hid, nearestIntDist_neg]
      exact check1DLeaf_u_bound hyL hyR dM mM
    have huP : nearestIntDist ((aP : ℝ) * ((B.q2 : ℝ) * y0) + (bP : ℝ) * (-(B.q1 : ℝ) * y0)) ≤
        ((maxNat (natAbsDiff (dP * yL) (scaleY * mP)) (natAbsDiff (dP * yR) (scaleY * mP)) : ℕ) : ℝ) /
          (scaleY : ℝ) := by
      have hid : (aP : ℝ) * ((B.q2 : ℝ) * y0) + (bP : ℝ) * (-(B.q1 : ℝ) * y0) = (dP : ℝ) * y0 := by
        rw [hdP_cast]; ring
      rw [hid]
      exact check1DLeaf_u_bound hyL hyR dP mP
    exact check1DLeaf_tag0_finish B aM bM aP bP dM dP delta
      (maxNat (natAbsDiff (dM * yL) (scaleY * mM)) (natAbsDiff (dM * yR) (scaleY * mM)))
      (maxNat (natAbsDiff (dP * yL) (scaleY * mP)) (natAbsDiff (dP * yR) (scaleY * mP)))
      hdM1_z hdMN_z hdP1_z hdPN_z hdM_cast hdP_cast hdelta_cast huM huP (ble_true_le hok)
  · rw [ite_false_eq_else htag0] at hok
    have htag1 : Nat.beq tag 1 = true := by
      by_cases h : Nat.beq tag 1 = true
      · exact h
      · rw [ite_false_eq_else h] at hok; exact absurd hok Bool.false_ne_true
    rw [ite_true_eq_then htag1] at hok
    rcases peel_guard hok with ⟨hc6, hok⟩
    rcases Bool.and_eq_true_iff.mp hc6 with ⟨hokM, hokP⟩
    rcases Bool.and_eq_true_iff.mp hok with ⟨hokL, hokR⟩
    exact check1DLeaf_tag1_finish B aM bM aP bP dM dP delta yL yR
      ((w / 262144) % 2) ((w / 524288) % 2) ((w / 1048576) % 64) ((w / 67108864) % 64)
      hyL hyR hdM1_z hdMN_z hdP1_z hdPN_z hdM_cast hdP_cast hdelta_cast hokM hokP
      (ble_true_le hokL) (ble_true_le hokR)

private lemma verify1DTree_sound {N : ℕ} {x : ℝ} (B : OrderedSternBrocotBracket N x)
    (fuel : List Unit) (ws : WordStream) (yL yR : ℕ) (y0 : ℝ)
    (hyL : (yL : ℝ) ≤ (scaleY : ℝ) * y0) (hyR : (scaleY : ℝ) * y0 ≤ (yR : ℝ))
    (hok : (verify1DTree fuel ws N B.q1 B.q2 yL yR).1 = true) :
    13 * ((N : ℝ) + 1) * uniformLittlewoodMinNat N x y0 ≤ 5 := by
  induction fuel generalizing ws yL yR with
  | nil => simp [verify1DTree] at hok
  | cons _ fs ih =>
    unfold verify1DTree at hok
    dsimp only at hok
    set p := pop32 ws
    set w := p.1
    set ws1 := p.2
    by_cases h3 : Nat.beq (w % 4) 3 = true
    · simp only [h3, ↓reduceIte] at hok
      set ym := (yL + yR) / 2
      have hokL : (verify1DTree fs ws1 N B.q1 B.q2 yL ym).1 = true := by
        cases hL : (verify1DTree fs ws1 N B.q1 B.q2 yL ym).1 <;> simp_all
      simp only [hokL, ↓reduceIte] at hok
      by_cases hy : (scaleY : ℝ) * y0 ≤ (ym : ℝ)
      · exact ih ws1 yL ym hyL hy hokL
      · have hy' : (ym : ℝ) ≤ (scaleY : ℝ) * y0 := le_of_not_ge hy
        exact ih (verify1DTree fs ws1 N B.q1 B.q2 yL ym).2 ym yR hy' hyR hok
    · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h2 : Nat.beq (w % 4) 2 = true
      · simp only [h2, ↓reduceIte] at hok
        set ym := w / 4
        have hokL : (verify1DTree fs ws1 N B.q1 B.q2 yL ym).1 = true := by
          cases hL : (verify1DTree fs ws1 N B.q1 B.q2 yL ym).1 <;> simp_all
        simp only [hokL, ↓reduceIte] at hok
        by_cases hy : (scaleY : ℝ) * y0 ≤ (ym : ℝ)
        · exact ih ws1 yL ym hyL hy hokL
        · have hy' : (ym : ℝ) ≤ (scaleY : ℝ) * y0 := le_of_not_ge hy
          exact ih (verify1DTree fs ws1 N B.q1 B.q2 yL ym).2 ym yR hy' hyR hok
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
        exact check1DLeaf_sound B hyL hyR hok

private lemma skipFinitePair_sound {N : ℕ} {x : ℝ}
    (B : OrderedSternBrocotBracket N x) (y : ℝ)
    (hskip : skipFinitePair N B.q1 B.q2 = true) :
    13 * ((N : ℝ) + 1) * uniformLittlewoodMinNat N x y ≤ 5 := by
  unfold skipFinitePair at hskip
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hskip
  rcases hskip with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · have h2q1 : 2 * B.q1 ≤ N := ble_true_le h1
    have hsum : 26 * (N + 1) ≤ 25 * (B.q1 + B.q2) := ble_true_le h2
    have hV0 : 0 ≤ uniformLittlewoodMinNat N x y := uniformLittlewoodMinNat_nonneg N x y
    set q1 : ℝ := (B.q1 : ℝ)
    set q2 : ℝ := (B.q2 : ℝ)
    set M : ℝ := q1 + q2
    set u : ℝ := -q1 * y
    set v : ℝ := q2 * y
    have hq1_pos : (1 : ℝ) ≤ q1 := by dsimp [q1]; exact_mod_cast B.hq1_pos
    have hq1_lt_q2 : q1 < q2 := by dsimp [q1, q2]; exact_mod_cast B.hq1_lt_q2
    have hM_pos : 0 < M := by linarith
    have hPair1 : M ^ 2 * uniformLittlewoodMinNat N x y ≤ q2 * nearestIntDist u + q1 * nearestIntDist v := by
      have h := B.am_ray_elimination y 0 1 1 0
        (by have := B.hq1_pos; omega) (by have := B.hq1_lt_q2; have := B.hq2_le; omega)
        (by have := B.hq1_pos; have := B.hq1_lt_q2; omega) (by have := B.hq2_le; omega)
      push_cast at h
      have hsimpM : ((1 : ℝ) * (B.q2 : ℝ) - (0 : ℝ) * (B.q1 : ℝ) +
          ((1 : ℝ) * (B.q1 : ℝ) - (0 : ℝ) * (B.q2 : ℝ))) = M := by dsimp [M, q1, q2]; ring
      have hsimpu : (0 : ℝ) * ((B.q2 : ℝ) * y) + (1 : ℝ) * (-(B.q1 : ℝ) * y) = u := by dsimp [u, q1]; ring
      have hsimpv : (1 : ℝ) * ((B.q2 : ℝ) * y) + (0 : ℝ) * (-(B.q1 : ℝ) * y) = v := by dsimp [v, q2]; ring
      rw [hsimpM, hsimpu, hsimpv] at h; dsimp [q1, q2]; linarith
    have hPair2 : M ^ 2 * uniformLittlewoodMinNat N x y ≤
        2 * (q2 - q1) * nearestIntDist (2 * u) + 4 * q1 * nearestIntDist (u + v) := by
      have h := B.am_ray_elimination y 0 2 1 1
        (by have := B.hq1_pos; omega) (by omega)
        (by have := B.hq1_lt_q2; omega) (by have := B.hq1_pos; have := B.hq2_le; omega)
      push_cast at h
      have hsimpM : ((1 : ℝ) * (B.q2 : ℝ) - (1 : ℝ) * (B.q1 : ℝ) +
          ((2 : ℝ) * (B.q1 : ℝ) - (0 : ℝ) * (B.q2 : ℝ))) = M := by dsimp [M, q1, q2]; ring
      have hsimp2u : (0 : ℝ) * ((B.q2 : ℝ) * y) + (2 : ℝ) * (-(B.q1 : ℝ) * y) = 2 * u := by dsimp [u, q1]; ring
      have hsimpuv : (1 : ℝ) * ((B.q2 : ℝ) * y) + (1 : ℝ) * (-(B.q1 : ℝ) * y) = u + v := by dsimp [u, v, q1, q2]; ring
      rw [hsimpM, hsimp2u, hsimpuv] at h; dsimp [q1, q2]; linarith
    have hdouble := nearestIntDist_two_mul_add_le_one u
    have htriple := nearestIntDist_triple_add_le_one u v
    have h5 : 5 * M ^ 2 * uniformLittlewoodMinNat N x y ≤ 2 * M := by
      have hcomb : 4 * (q2 * nearestIntDist u + q1 * nearestIntDist v) +
          (2 * (q2 - q1) * nearestIntDist (2 * u) + 4 * q1 * nearestIntDist (u + v)) =
          2 * (q2 - q1) * (2 * nearestIntDist u + nearestIntDist (2 * u)) +
            4 * q1 * (nearestIntDist u + nearestIntDist v + nearestIntDist (u + v)) := by ring
      nlinarith [hPair1, hPair2, hcomb, hdouble, htriple]
    have hMV : 5 * M * uniformLittlewoodMinNat N x y ≤ 2 := by nlinarith [h5, hM_pos]
    have hsumR : 26 * ((N : ℝ) + 1) ≤ 25 * M := by dsimp [M, q1, q2]; exact_mod_cast hsum
    nlinarith [hMV, hsumR, hV0]
  · have h2q1 : N + 1 ≤ 2 * B.q1 := ble_true_le h1
    have h13 : 13 * (N + 1) ≤ 25 * B.q1 := ble_true_le h2
    have hV0 : 0 ≤ uniformLittlewoodMinNat N x y := uniformLittlewoodMinNat_nonneg N x y
    set q1 : ℝ := (B.q1 : ℝ)
    set q2 : ℝ := (B.q2 : ℝ)
    set u : ℝ := -q1 * y
    set v : ℝ := q2 * y
    have hq1_pos : (1 : ℝ) ≤ q1 := by dsimp [q1]; exact_mod_cast B.hq1_pos
    have hq1_lt_q2 : q1 < q2 := by dsimp [q1, q2]; exact_mod_cast B.hq1_lt_q2
    have h2q1_sub_pos : (1 : ℝ) ≤ 2 * q1 - q2 := by
      have hq2N : (B.q2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast B.hq2_le
      have h2q1N : (N : ℝ) + 1 ≤ 2 * q1 := by dsimp [q1]; exact_mod_cast h2q1
      dsimp [q2]; linarith
    have hPair3 : q2 ^ 2 * uniformLittlewoodMinNat N x y ≤
        (q2 - q1) * nearestIntDist u + q1 * nearestIntDist (u + v) := by
      have h := B.am_ray_elimination y 0 1 1 1
        (by have := B.hq1_pos; omega) (by have := B.hq1_lt_q2; have := B.hq2_le; omega)
        (by have := B.hq1_lt_q2; omega) (by have := B.hq1_pos; have := B.hq2_le; omega)
      push_cast at h
      have hsimpq2 : ((1 : ℝ) * (B.q2 : ℝ) - (1 : ℝ) * (B.q1 : ℝ) +
          ((1 : ℝ) * (B.q1 : ℝ) - (0 : ℝ) * (B.q2 : ℝ))) = q2 := by dsimp [q1, q2]; ring
      have hsimpu : (0 : ℝ) * ((B.q2 : ℝ) * y) + (1 : ℝ) * (-(B.q1 : ℝ) * y) = u := by dsimp [u, q1]; ring
      have hsimpuv : (1 : ℝ) * ((B.q2 : ℝ) * y) + (1 : ℝ) * (-(B.q1 : ℝ) * y) = u + v := by dsimp [u, v, q1, q2]; ring
      rw [hsimpq2, hsimpu, hsimpuv] at h; dsimp [q1, q2]; linarith
    have hPair4 : 2 * q1 ^ 2 * uniformLittlewoodMinNat N x y ≤
        q2 * nearestIntDist (v + 2 * u) + (2 * q1 - q2) * nearestIntDist v := by
      have h := B.am_ray_elimination y 1 2 1 0
        (by have := B.hq2_le; omega) (by have := B.hq1_lt_q2; have := B.hq2_le; omega)
        (by have := B.hq1_pos; have := B.hq1_lt_q2; omega) (by have := B.hq2_le; omega)
      push_cast at h
      have hsimp2q1 : ((1 : ℝ) * (B.q2 : ℝ) - (0 : ℝ) * (B.q1 : ℝ) +
          ((2 : ℝ) * (B.q1 : ℝ) - (1 : ℝ) * (B.q2 : ℝ))) = 2 * q1 := by dsimp [q1, q2]; ring
      have hsimpv2u : (1 : ℝ) * ((B.q2 : ℝ) * y) + (2 : ℝ) * (-(B.q1 : ℝ) * y) = v + 2 * u := by dsimp [u, v, q1, q2]; ring
      have hsimpv : (1 : ℝ) * ((B.q2 : ℝ) * y) + (0 : ℝ) * (-(B.q1 : ℝ) * y) = v := by dsimp [v, q2]; ring
      rw [hsimp2q1, hsimpv2u, hsimpv] at h; dsimp [q1, q2]; linarith
    have hPair1 : (q1 + q2) ^ 2 * uniformLittlewoodMinNat N x y ≤
        q2 * nearestIntDist u + q1 * nearestIntDist v := by
      have h := B.am_ray_elimination y 0 1 1 0
        (by have := B.hq1_pos; omega) (by have := B.hq1_lt_q2; have := B.hq2_le; omega)
        (by have := B.hq1_pos; have := B.hq1_lt_q2; omega) (by have := B.hq2_le; omega)
      push_cast at h
      have hsimpM : ((1 : ℝ) * (B.q2 : ℝ) - (0 : ℝ) * (B.q1 : ℝ) +
          ((1 : ℝ) * (B.q1 : ℝ) - (0 : ℝ) * (B.q2 : ℝ))) = q1 + q2 := by dsimp [q1, q2]; ring
      have hsimpu : (0 : ℝ) * ((B.q2 : ℝ) * y) + (1 : ℝ) * (-(B.q1 : ℝ) * y) = u := by dsimp [u, q1]; ring
      have hsimpv : (1 : ℝ) * ((B.q2 : ℝ) * y) + (0 : ℝ) * (-(B.q1 : ℝ) * y) = v := by dsimp [v, q2]; ring
      rw [hsimpM, hsimpu, hsimpv] at h; dsimp [q1, q2]; linarith
    set w1 : ℝ := 2 * q1 - q2
    set w3 : ℝ := q2
    set w4 : ℝ := q2 - q1
    have hw1 : 0 ≤ w1 := by dsimp [w1]; linarith
    have hw3 : 0 ≤ w3 := by dsimp [w3]; linarith
    have hw4 : 0 ≤ w4 := by dsimp [w4]; linarith
    have htriple1 := nearestIntDist_triple_add_le_one u v
    have htriple2 := nearestIntDist_shifted_triple_le_one u v
    have hlhs_id : w1 * (q1 + q2) ^ 2 + w3 * q2 ^ 2 + w4 * (2 * q1 ^ 2) =
        (q1 * q2) * (5 * q1) := by
      dsimp [w1, w3, w4]; ring
    have hrhs_id : w1 * (q2 * nearestIntDist u + q1 * nearestIntDist v) +
        w3 * ((q2 - q1) * nearestIntDist u + q1 * nearestIntDist (u + v)) +
        w4 * (q2 * nearestIntDist (v + 2 * u) + (2 * q1 - q2) * nearestIntDist v) =
        q2 * (2 * q1 - q2) *
            (nearestIntDist u + nearestIntDist v + nearestIntDist (u + v)) +
          q2 * (q2 - q1) *
            (nearestIntDist u + nearestIntDist (u + v) + nearestIntDist (v + 2 * u)) := by
      dsimp [w1, w3, w4]; ring
    have hsum_le : (q1 * q2) * (5 * q1 * uniformLittlewoodMinNat N x y) ≤ (q1 * q2) * 1 := by
      have hcomb1 : (w1 * (q1 + q2) ^ 2 + w3 * q2 ^ 2 + w4 * (2 * q1 ^ 2)) *
          uniformLittlewoodMinNat N x y ≤
          w1 * (q2 * nearestIntDist u + q1 * nearestIntDist v) +
            w3 * ((q2 - q1) * nearestIntDist u + q1 * nearestIntDist (u + v)) +
            w4 * (q2 * nearestIntDist (v + 2 * u) + (2 * q1 - q2) * nearestIntDist v) := by
        nlinarith [mul_le_mul_of_nonneg_left hPair1 hw1,
          mul_le_mul_of_nonneg_left hPair3 hw3,
          mul_le_mul_of_nonneg_left hPair4 hw4]
      have hfac1 : 0 ≤ q2 * (2 * q1 - q2) := by nlinarith
      have hfac2 : 0 ≤ q2 * (q2 - q1) := by nlinarith
      have hrhs_le :
          q2 * (2 * q1 - q2) *
              (nearestIntDist u + nearestIntDist v + nearestIntDist (u + v)) +
            q2 * (q2 - q1) *
              (nearestIntDist u + nearestIntDist (u + v) + nearestIntDist (v + 2 * u)) ≤
          q1 * q2 := by
        have hstep := add_le_add (mul_le_mul_of_nonneg_left htriple1 hfac1)
          (mul_le_mul_of_nonneg_left htriple2 hfac2)
        linarith [hstep, show q2 * (2 * q1 - q2) * 1 + q2 * (q2 - q1) * 1 = q1 * q2 by ring]
      rw [hlhs_id, hrhs_id] at hcomb1
      linarith
    have hpos_pref : 0 < q1 * q2 := by nlinarith
    have h5q1 : 5 * q1 * uniformLittlewoodMinNat N x y ≤ 1 := le_of_mul_le_mul_left hsum_le hpos_pref
    have h13R : 13 * ((N : ℝ) + 1) ≤ 25 * q1 := by dsimp [q1]; exact_mod_cast h13
    nlinarith [h5q1, h13R, hV0]
  · have h13 : 13 * B.q1 ≤ N := ble_true_le h1
    have h170 : 169 * (N + 1) ≤ 170 * B.q2 := ble_true_le h2
    have hf7 : Nat.fib (2 * 4 - 1) = 13 := by decide
    have hf9 : Nat.fib (2 * 4 + 1) = 34 := by decide
    have hfib := B.small_bracket_oddFib_bound y (r := 4) (by decide) (by simpa [hf7] using h13)
    have hq2V : (B.q2 : ℝ) * uniformLittlewoodMinNat N x y ≤ 13 / 34 := by
      rw [hf7, hf9] at hfib; norm_num at hfib; exact hfib.1
    have h170R : 169 * ((N : ℝ) + 1) ≤ 170 * (B.q2 : ℝ) := by exact_mod_cast h170
    have hV0 : 0 ≤ uniformLittlewoodMinNat N x y := uniformLittlewoodMinNat_nonneg N x y
    nlinarith [hq2V, h170R, hV0]

private lemma verifyQ2List_sound {N : ℕ} {x : ℝ} (B : OrderedSternBrocotBracket N x)
    (hcop : Nat.Coprime B.q1 B.q2)
    (q2s : List ℕ) (ws : WordStream) (y0 : ℝ) (hy0 : 0 ≤ y0) (hy1 : y0 ≤ 1 / 2)
    (hq2_mem : B.q2 ∈ q2s)
    (hok : (verifyQ2List N B.q1 q2s ws).1 = true) :
    13 * ((N : ℝ) + 1) * uniformLittlewoodMinNat N x y0 ≤ 5 := by
  induction q2s generalizing ws with
  | nil => simp at hq2_mem
  | cons q2 qs ih =>
    unfold verifyQ2List at hok
    dsimp only at hok
    simp only [List.mem_cons] at hq2_mem
    by_cases hskip : (hasCommonPrime27 B.q1 q2 || skipFinitePair N B.q1 q2) = true
    · simp only [hskip, ↓reduceIte] at hok
      rcases hq2_mem with rfl | hmem
      · rw [coprime_hasCommonPrime27_false hcop, Bool.false_or] at hskip
        exact skipFinitePair_sound B y0 hskip
      · exact ih ws hmem hok
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hok
      have htree : (verify1DTree fuel32 ws N B.q1 q2 0 halfY).1 = true := by
        cases h1 : (verify1DTree fuel32 ws N B.q1 q2 0 halfY).1 <;> simp_all
      simp only [htree, ↓reduceIte] at hok
      rcases hq2_mem with rfl | hmem
      · have hyL : ((0 : ℕ) : ℝ) ≤ (scaleY : ℝ) * y0 := by
          have hscY : (0 : ℝ) ≤ scaleY := by unfold scaleY; norm_num
          simpa using mul_nonneg hscY hy0
        have hyR : (scaleY : ℝ) * y0 ≤ (halfY : ℝ) := by
          have hscY : (scaleY : ℝ) = 2 * (halfY : ℝ) := by unfold scaleY halfY; norm_num
          nlinarith
        exact verify1DTree_sound B fuel32 ws 0 halfY y0 hyL hyR htree
      · exact ih (verify1DTree fuel32 ws N B.q1 q2 0 halfY).2 hmem hok

private lemma verifyQ1List_sound {N : ℕ} {x : ℝ} (B : OrderedSternBrocotBracket N x)
    (hcop : Nat.Coprime B.q1 B.q2)
    (q1s : List ℕ) (ws : WordStream) (y0 : ℝ) (hy0 : 0 ≤ y0) (hy1 : y0 ≤ 1 / 2)
    (hq1_mem : B.q1 ∈ q1s)
    (hok : (verifyQ1List N q1s ws).1 = true) :
    13 * ((N : ℝ) + 1) * uniformLittlewoodMinNat N x y0 ≤ 5 := by
  induction q1s generalizing ws with
  | nil => simp at hq1_mem
  | cons q1 qs ih =>
    unfold verifyQ1List at hok
    dsimp only at hok
    simp only [List.mem_cons] at hq1_mem
    set q2Start := maxNat (q1 + 1) (N + 1 - q1)
    set q2List := if Nat.ble q2Start N then rangeAsc q2Start (N + 1 - q2Start) else []
    have hok2 : (verifyQ2List N q1 q2List ws).1 = true := by
      cases h1 : (verifyQ2List N q1 q2List ws).1 <;> simp_all
    simp only [hok2, ↓reduceIte] at hok
    rcases hq1_mem with rfl | hmem
    · have hq2_ge : q2Start ≤ B.q2 := by
        dsimp [q2Start]
        have h1 : B.q1 + 1 ≤ B.q2 := B.hq1_lt_q2
        have h2 : N + 1 - B.q1 ≤ B.q2 := by have := B.hsum_gt; omega
        unfold maxNat
        by_cases hm : B.q1 + 1 ≤ N + 1 - B.q1
        · rw [Nat.ble_eq.mpr hm]; simp only [↓reduceIte]; exact h2
        · have hb : Nat.ble (B.q1 + 1) (N + 1 - B.q1) = false := by
            cases h' : Nat.ble (B.q1 + 1) (N + 1 - B.q1)
            · rfl
            · exact absurd (Nat.ble_eq.mp h') hm
          rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]; exact h1
      have hq2_le : q2Start ≤ N := le_trans hq2_ge B.hq2_le
      have hq2_mem : B.q2 ∈ q2List := by
        dsimp [q2List]
        rw [Nat.ble_eq.mpr hq2_le]; simp only [↓reduceIte]
        exact mem_rangeAsc hq2_ge (by have := B.hq2_le; omega)
      exact verifyQ2List_sound B hcop q2List ws y0 hy0 hy1 hq2_mem hok2
    · exact ih (verifyQ2List N q1 q2List ws).2 hmem hok

private lemma verifyNList_sound (Ns : List ℕ) (ws : WordStream)
    {N : ℕ} (hN2 : 2 ≤ N) (hN_mem : N ∈ Ns) (x y0 : ℝ) (hy0 : 0 ≤ y0) (hy1 : y0 ≤ 1 / 2)
    (hok : (verifyNList Ns ws).1 = true) :
    13 * ((N : ℝ) + 1) * uniformLittlewoodMinNat N x y0 ≤ 5 := by
  induction Ns generalizing ws with
  | nil => simp at hN_mem
  | cons M Ms ih =>
    unfold verifyNList at hok
    dsimp only at hok
    simp only [List.mem_cons] at hN_mem
    have hok1 : (verifyQ1List M (rangeAsc 1 (M - 1)) ws).1 = true := by
      cases h1 : (verifyQ1List M (rangeAsc 1 (M - 1)) ws).1 <;> simp_all
    simp only [hok1, ↓reduceIte] at hok
    rcases hN_mem with rfl | hmem
    · let B := orderedSternBrocotBracket N hN2 x
      have hcop : Nat.Coprime B.q1 B.q2 := orderedSternBrocotBracket_coprime hN2 x
      have hq1_mem : B.q1 ∈ rangeAsc 1 (N - 1) := by
        apply mem_rangeAsc B.hq1_pos
        have := B.hq1_lt_q2; have := B.hq2_le; omega
      exact verifyQ1List_sound B hcop (rangeAsc 1 (N - 1)) ws y0 hy0 hy1 hq1_mem hok1
    · exact ih (verifyQ1List M (rangeAsc 1 (M - 1)) ws).2 hmem hok

private lemma uniformLittlewoodMinNat_le_5_div_13_of_5_le_27 {N : ℕ} (hN5 : 5 ≤ N) (hN27 : N ≤ 27)
    (x y : ℝ) :
    13 * ((N : ℝ) + 1) * uniformLittlewoodMinNat N x y ≤ 5 := by
  rcases has_nearestIntDist_shift y with ⟨y0, hy0, hy1, hy_eq⟩
  have hV_eq : uniformLittlewoodMinNat N x y = uniformLittlewoodMinNat N x y0 := by
    have hN1 : 1 ≤ N := by omega
    simp only [uniformLittlewoodMinNat, hN1, ↓reduceDIte]
    congr 1; ext q
    congr 1
    exact hy_eq (q : ℤ)
  rw [hV_eq]
  have hN_mem : N ∈ rangeAsc 5 23 := mem_rangeAsc hN5 (by omega)
  exact verifyNList_sound (rangeAsc 5 23) (initStream finiteScalesTree) (by omega)
    hN_mem x y0 hy0 hy1 finiteScales_cert_ok

end FiniteScale1DSoundness

section InfiniteScale3DSoundness

private lemma prodRangeShifted_sound {xLo xHi eL eR : ℕ} {X E : ℝ}
    (hxLo : (xLo : ℝ) ≤ X) (hxHi : X ≤ (xHi : ℝ)) (hXMax : X ≤ (scaleT : ℝ))
    (heL : (eL : ℝ) ≤ E) (heR : E ≤ (eR : ℝ)) (heMax : eR ≤ scaleE) :
    ((prodRangeShifted xLo xHi eL eR).1 : ℝ) ≤
      (halfE : ℝ) * (scaleT : ℝ) + X * (E - (halfE : ℝ)) ∧
    (halfE : ℝ) * (scaleT : ℝ) + X * (E - (halfE : ℝ)) ≤
      ((prodRangeShifted xLo xHi eL eR).2 : ℝ) := by
  unfold prodRangeShifted
  dsimp only
  have hscE : scaleE = 2 * halfE := by unfold scaleE halfE; norm_num
  have hx0 : 0 ≤ X := le_trans (Nat.cast_nonneg xLo) hxLo
  have heMaxR : (eR : ℝ) ≤ 2 * (halfE : ℝ) := by exact_mod_cast (hscE ▸ heMax)
  have hxLo0 : (0 : ℝ) ≤ xLo := Nat.cast_nonneg xLo
  constructor
  · by_cases h : halfE ≤ eL
    · rw [Nat.ble_eq.mpr h]; simp only [↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h]
      have h1 : 0 ≤ (eL : ℝ) - (halfE : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr h)
      nlinarith
    · have hb : Nat.ble halfE eL = false :=
        Bool.eq_false_iff.mpr (fun h' => h (Nat.ble_eq.mp h'))
      have hlt : eL ≤ halfE := by omega
      by_cases hsub : xHi * (halfE - eL) ≤ halfE * scaleT
      · rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_sub hlt]
        by_cases hE : (halfE : ℝ) ≤ E
        · have h2 : 0 ≤ X * (E - (halfE : ℝ)) := mul_nonneg hx0 (sub_nonneg.mpr hE)
          have h3 : 0 ≤ (xHi : ℝ) * ((halfE : ℝ) - (eL : ℝ)) := by
            exact mul_nonneg (Nat.cast_nonneg xHi) (sub_nonneg.mpr (Nat.cast_le.mpr hlt))
          linarith
        · have hE' : E ≤ (halfE : ℝ) := le_of_not_ge hE
          nlinarith [show (halfE : ℝ) - E ≤ (halfE : ℝ) - (eL : ℝ) by linarith]
      · have hzero : halfE * scaleT - xHi * (halfE - eL) = 0 := by omega
        rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, hzero, Nat.cast_zero]
        have hE0 : 0 ≤ E := le_trans (Nat.cast_nonneg eL) heL
        have hhalfE0 : (0 : ℝ) ≤ halfE := Nat.cast_nonneg halfE
        nlinarith
  · by_cases h : halfE ≤ eR
    · rw [Nat.ble_eq.mpr h]; simp only [↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h]
      by_cases hE : (halfE : ℝ) ≤ E
      · have h1 : 0 ≤ E - (halfE : ℝ) := sub_nonneg.mpr hE
        have h2 : E - (halfE : ℝ) ≤ (eR : ℝ) - (halfE : ℝ) := by linarith
        nlinarith
      · have hE' : E ≤ (halfE : ℝ) := le_of_not_ge hE
        have h1 : X * (E - (halfE : ℝ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0 (sub_nonpos.mpr hE')
        have h2 : 0 ≤ (xHi : ℝ) * ((eR : ℝ) - (halfE : ℝ)) :=
          mul_nonneg (Nat.cast_nonneg xHi) (sub_nonneg.mpr (Nat.cast_le.mpr h))
        linarith
    · have hb : Nat.ble halfE eR = false :=
        Bool.eq_false_iff.mpr (fun h' => h (Nat.ble_eq.mp h'))
      have hlt : eR ≤ halfE := by omega
      have hsub : xLo * (halfE - eR) ≤ halfE * scaleT := by
        have hxLoMax : xLo ≤ scaleT := by exact_mod_cast (le_trans hxLo hXMax)
        nlinarith [show (halfE - eR : ℕ) ≤ halfE by omega]
      rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_sub hlt]
      have hER : E ≤ (halfE : ℝ) := le_trans heR (Nat.cast_le.mpr hlt)
      nlinarith [show (halfE : ℝ) - (eR : ℝ) ≤ (halfE : ℝ) - E by linarith]

private lemma le_ceil_div_mul (D S : ℕ) (hS : 0 < S) : D ≤ ((D + S - 1) / S) * S := by
  have hmod := Nat.mod_lt (D + S - 1) hS
  have hdiv := Nat.div_add_mod (D + S - 1) S
  have hmul : S * ((D + S - 1) / S) = ((D + S - 1) / S) * S := Nat.mul_comm _ _
  omega

private lemma u_bound_of_shifted_prod (k uL uR mSh pLo pHi : ℕ) (u0 X δ : ℝ)
    (huL : (uL : ℝ) ≤ (scaleU : ℝ) * u0) (huR : (scaleU : ℝ) * u0 ≤ (uR : ℝ))
    (hpLo : (pLo : ℝ) ≤ (halfE : ℝ) * (scaleT : ℝ) + X * ((scaleU : ℝ) * δ))
    (hpHi : (halfE : ℝ) * (scaleT : ℝ) + X * ((scaleU : ℝ) * δ) ≤ (pHi : ℝ)) :
    let zLo := scaleT * (k * uL + 4 * scaleU) + pLo
    let zHi := scaleT * (k * uR + 4 * scaleU) + pHi
    let target := scaleT * (mSh * scaleU + halfE)
    let u := minNat halfU
      ((maxNat (natAbsDiff zLo target) (natAbsDiff zHi target) + scaleT - 1) / scaleT)
    nearestIntDist ((k : ℝ) * u0 + (X / (scaleT : ℝ)) * δ) ≤ (u : ℝ) / (scaleU : ℝ) := by
  intro zLo zHi target u
  have hscT : (0 : ℝ) < scaleT := by unfold scaleT; norm_num
  have hscU : (0 : ℝ) < scaleU := by unfold scaleU; norm_num
  set z : ℝ := (k : ℝ) * u0 + (X / (scaleT : ℝ)) * δ
  have hhalf : (scaleU : ℝ) * nearestIntDist z ≤ (halfU : ℝ) := by
    have h1 := nearestIntDist_le_half z
    unfold scaleU halfU; norm_num; linarith
  set D : ℕ := maxNat (natAbsDiff zLo target) (natAbsDiff zHi target)
  set Q : ℕ := (D + scaleT - 1) / scaleT
  have hQ : (scaleU : ℝ) * nearestIntDist z ≤ (Q : ℝ) := by
    have hnd := nearestIntDist_le_abs_sub_int z ((mSh : ℤ) - 4)
    set Z : ℝ := (scaleT : ℝ) * ((k : ℝ) * ((scaleU : ℝ) * u0) + 4 * (scaleU : ℝ)) +
      ((halfE : ℝ) * (scaleT : ℝ) + X * ((scaleU : ℝ) * δ))
    have hkT : 0 ≤ (scaleT : ℝ) * (k : ℝ) := mul_nonneg hscT.le (Nat.cast_nonneg k)
    have hZ_lo : (zLo : ℝ) ≤ Z := by
      dsimp [zLo, Z]; push_cast
      have h1 : ((scaleT : ℝ) * (k : ℝ)) * (uL : ℝ) ≤
          ((scaleT : ℝ) * (k : ℝ)) * ((scaleU : ℝ) * u0) :=
        mul_le_mul_of_nonneg_left huL hkT
      linarith
    have hZ_hi : Z ≤ (zHi : ℝ) := by
      dsimp [zHi, Z]; push_cast
      have h1 : ((scaleT : ℝ) * (k : ℝ)) * ((scaleU : ℝ) * u0) ≤
          ((scaleT : ℝ) * (k : ℝ)) * (uR : ℝ) :=
        mul_le_mul_of_nonneg_left huR hkT
      linarith
    have hdiff : Z - (target : ℝ) =
        (scaleT : ℝ) * ((scaleU : ℝ) * (z - (((mSh : ℤ) - 4 : ℤ) : ℝ))) := by
      dsimp [Z, target, z]; push_cast; field_simp [hscT.ne']; ring
    have habs_Z : |Z - (target : ℝ)| ≤ (D : ℝ) := by
      have hD_eq : (D : ℝ) = max |(zLo : ℝ) - (target : ℝ)| |(zHi : ℝ) - (target : ℝ)| := by
        dsimp [D]; rw [maxNat_eq_max, natAbsDiff_cast, natAbsDiff_cast]
      rw [hD_eq, abs_le]
      constructor
      · linarith [neg_abs_le ((zLo : ℝ) - (target : ℝ)),
          le_max_left |(zLo : ℝ) - (target : ℝ)| |(zHi : ℝ) - (target : ℝ)|]
      · linarith [le_abs_self ((zHi : ℝ) - (target : ℝ)),
          le_max_right |(zLo : ℝ) - (target : ℝ)| |(zHi : ℝ) - (target : ℝ)|]
    have hD_le : (D : ℝ) ≤ (Q : ℝ) * (scaleT : ℝ) := by
      exact_mod_cast le_ceil_div_mul D scaleT (by unfold scaleT; decide)
    have habs_mul : (scaleT : ℝ) * ((scaleU : ℝ) * |z - (((mSh : ℤ) - 4 : ℤ) : ℝ)|) =
        |Z - (target : ℝ)| := by
      rw [hdiff, abs_mul, abs_mul, abs_of_pos hscT, abs_of_pos hscU]
    have h1 : (scaleT : ℝ) * ((scaleU : ℝ) * nearestIntDist z) ≤ (scaleT : ℝ) * (Q : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hnd (mul_pos hscT hscU).le]
    exact le_of_mul_le_mul_left h1 hscT
  have hu_eq : (u : ℝ) = min (halfU : ℝ) (Q : ℝ) := by
    dsimp [u, Q, D]; exact minNat_eq_min halfU Q
  rw [le_div_iff₀ hscU, mul_comm, hu_eq]
  exact le_min hhalf hQ

private lemma exists_u0_eps_for_bracket {N : ℕ} {x : ℝ} (B : OrderedSternBrocotBracket N x)
    (y : ℝ) :
    ∃ u0 eps : ℝ, 0 ≤ u0 ∧ u0 ≤ 1 / 2 ∧ -1 / 2 ≤ eps ∧ eps ≤ 1 / 2 ∧
      ∀ (a b : ℕ),
        nearestIntDist ((a : ℝ) * ((B.q2 : ℝ) * y) + (b : ℝ) * (-(B.q1 : ℝ) * y)) =
          nearestIntDist (((a + b : ℕ) : ℝ) * u0 +
            (((a + b : ℕ) : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))) - (a : ℝ)) * eps) := by
  set M : ℝ := (B.q1 : ℝ) + (B.q2 : ℝ)
  set θ : ℝ := (B.q1 : ℝ) / M
  have hM_pos : 0 < M := by
    have : (1 : ℝ) ≤ B.q1 := by exact_mod_cast B.hq1_pos
    have : (0 : ℝ) ≤ B.q2 := Nat.cast_nonneg B.q2
    dsimp [M]; linarith
  set n : ℤ := round (M * y)
  set eps0 : ℝ := M * y - (n : ℝ)
  have heps0_abs : |eps0| ≤ 1 / 2 := abs_sub_round (M * y)
  set k0 : ℤ := round (θ * (n : ℝ))
  set r : ℝ := θ * (n : ℝ) - (k0 : ℝ)
  have hr_abs : |r| ≤ 1 / 2 := abs_sub_round (θ * (n : ℝ))
  have hq1y : (B.q1 : ℝ) * y = θ * (n : ℝ) + θ * eps0 := by
    dsimp [eps0, θ]
    have h1 : (B.q1 : ℝ) / M * (n : ℝ) + (B.q1 : ℝ) / M * (M * y - (n : ℝ)) =
        ((B.q1 : ℝ) / M * M) * y := by ring
    rw [h1, div_mul_cancel₀ _ hM_pos.ne']
  have hq2y : -(B.q2 : ℝ) * y = -(n : ℝ) + θ * (n : ℝ) - (1 - θ) * eps0 := by
    have hsum_y : (B.q1 : ℝ) * y + (B.q2 : ℝ) * y = M * y := by dsimp [M]; ring
    dsimp [eps0]; linarith [hq1y, hsum_y]
  rcases le_total 0 r with hr0 | hr0
  · refine ⟨r, eps0, hr0, by linarith [abs_le.mp hr_abs],
      by linarith [abs_le.mp heps0_abs], by linarith [abs_le.mp heps0_abs], ?_⟩
    intro a b
    have hid : -((a : ℝ) * ((B.q2 : ℝ) * y) + (b : ℝ) * (-(B.q1 : ℝ) * y)) =
        ((a + b : ℕ) : ℝ) * r + (((a + b : ℕ) : ℝ) * θ - (a : ℝ)) * eps0 +
          (((b : ℤ) * k0 - (a : ℤ) * (n - k0) : ℤ) : ℝ) := by
      have h1 : -((a : ℝ) * ((B.q2 : ℝ) * y) + (b : ℝ) * (-(B.q1 : ℝ) * y)) =
          (a : ℝ) * (-(B.q2 : ℝ) * y) + (b : ℝ) * ((B.q1 : ℝ) * y) := by ring
      rw [h1, hq1y, hq2y]
      dsimp [r]
      push_cast; ring
    rw [← nearestIntDist_neg, hid, nearestIntDist_add_int]
  · refine ⟨-r, -eps0, by linarith, by linarith [abs_le.mp hr_abs],
      by linarith [abs_le.mp heps0_abs], by linarith [abs_le.mp heps0_abs], ?_⟩
    intro a b
    have hid : (a : ℝ) * ((B.q2 : ℝ) * y) + (b : ℝ) * (-(B.q1 : ℝ) * y) =
        ((a + b : ℕ) : ℝ) * (-r) + (((a + b : ℕ) : ℝ) * θ - (a : ℝ)) * (-eps0) +
          ((-(b : ℤ) * k0 + (a : ℤ) * (n - k0) : ℤ) : ℝ) := by
      have h1 : (a : ℝ) * ((B.q2 : ℝ) * y) + (b : ℝ) * (-(B.q1 : ℝ) * y) =
          -(a : ℝ) * (-(B.q2 : ℝ) * y) - (b : ℝ) * ((B.q1 : ℝ) * y) := by ring
      rw [h1, hq1y, hq2y]
      dsimp [r]
      push_cast; ring
    rw [hid, nearestIntDist_add_int]

private lemma check3DLeaf_dM_ge_one {N : ℕ} (_hN28 : 28 ≤ N) {x : ℝ}
    (B : OrderedSternBrocotBracket N x) (hcop : Nat.Coprime B.q1 B.q2)
    (aM bM tL : ℕ) (hk1 : 1 ≤ aM + bM) (hk27 : aM + bM ≤ 27)
    (ht1 : scaleT * aM ≤ (aM + bM) * tL)
    (htL : (tL : ℝ) ≤ (scaleT : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ)))) :
    1 ≤ (bM : ℤ) * (B.q1 : ℤ) - (aM : ℤ) * (B.q2 : ℤ) := by
  have hM29 : 29 ≤ B.q1 + B.q2 := by have := B.hsum_gt; omega
  have hscT_pos : (0 : ℝ) < scaleT := by unfold scaleT; norm_num
  have hM_pos : (0 : ℝ) < (B.q1 : ℝ) + (B.q2 : ℝ) := by
    have := B.hq1_pos; have := B.hq1_lt_q2; positivity
  have h1 : (scaleT : ℝ) * (aM : ℝ) ≤ ((aM + bM : ℕ) : ℝ) *
      ((scaleT : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ)))) := by
    have h0 : (scaleT : ℝ) * (aM : ℝ) ≤ ((aM + bM : ℕ) : ℝ) * (tL : ℝ) := by exact_mod_cast ht1
    exact le_trans h0 (mul_le_mul_of_nonneg_left htL (Nat.cast_nonneg (aM + bM)))
  have h2 : aM * (B.q1 + B.q2) ≤ (aM + bM) * B.q1 := by
    have h3 : (aM : ℝ) * ((B.q1 : ℝ) + (B.q2 : ℝ)) ≤ ((aM + bM : ℕ) : ℝ) * (B.q1 : ℝ) := by
      have h4 : (aM : ℝ) ≤ ((aM + bM : ℕ) : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))) :=
        le_of_mul_le_mul_left (by linarith) hscT_pos
      rwa [mul_div_assoc', le_div_iff₀ hM_pos] at h4
    exact_mod_cast h3
  have hle : aM * B.q2 ≤ bM * B.q1 := by nlinarith
  by_contra hlt
  have heq : aM * B.q2 = bM * B.q1 := by omega
  rcases hcop.dvd_of_dvd_mul_right ⟨bM, by rw [heq, mul_comm]⟩ with ⟨c, hc⟩
  have hbc : bM = B.q2 * c := by
    have hq1_ne : B.q1 ≠ 0 := by have := B.hq1_pos; omega
    have : B.q1 * (B.q2 * c) = B.q1 * bM := by
      calc B.q1 * (B.q2 * c) = (B.q1 * c) * B.q2 := by ring
        _ = aM * B.q2 := by rw [← hc]
        _ = B.q1 * bM := by rw [heq, mul_comm]
    exact (Nat.mul_right_inj hq1_ne).mp this.symm
  have hk_eq : aM + bM = (B.q1 + B.q2) * c := by rw [hc, hbc]; ring
  have hc0 : c = 0 := by nlinarith [hk27, hM29, hk_eq]
  have : aM + bM = 0 := by rw [hk_eq, hc0, mul_zero]
  omega

private lemma check3DLeaf_dP_ge_one {N : ℕ} (_hN28 : 28 ≤ N) {x : ℝ}
    (B : OrderedSternBrocotBracket N x) (hcop : Nat.Coprime B.q1 B.q2)
    (aP bP tR : ℕ) (hk1 : 1 ≤ aP + bP) (hk27 : aP + bP ≤ 27)
    (ht2 : (aP + bP) * tR ≤ scaleT * aP)
    (htR : (scaleT : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))) ≤ (tR : ℝ)) :
    1 ≤ (aP : ℤ) * (B.q2 : ℤ) - (bP : ℤ) * (B.q1 : ℤ) := by
  have hM29 : 29 ≤ B.q1 + B.q2 := by have := B.hsum_gt; omega
  have hscT_pos : (0 : ℝ) < scaleT := by unfold scaleT; norm_num
  have hM_pos : (0 : ℝ) < (B.q1 : ℝ) + (B.q2 : ℝ) := by
    have := B.hq1_pos; have := B.hq1_lt_q2; positivity
  have h1 : ((aP + bP : ℕ) : ℝ) *
      ((scaleT : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ)))) ≤ (scaleT : ℝ) * (aP : ℝ) := by
    have h0 : ((aP + bP : ℕ) : ℝ) * (tR : ℝ) ≤ (scaleT : ℝ) * (aP : ℝ) := by exact_mod_cast ht2
    exact le_trans (mul_le_mul_of_nonneg_left htR (Nat.cast_nonneg (aP + bP))) h0
  have h2 : (aP + bP) * B.q1 ≤ aP * (B.q1 + B.q2) := by
    have h3 : ((aP + bP : ℕ) : ℝ) * (B.q1 : ℝ) ≤ (aP : ℝ) * ((B.q1 : ℝ) + (B.q2 : ℝ)) := by
      have h4 : ((aP + bP : ℕ) : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))) ≤ (aP : ℝ) :=
        le_of_mul_le_mul_left (by linarith) hscT_pos
      rwa [mul_div_assoc', div_le_iff₀ hM_pos] at h4
    exact_mod_cast h3
  have hle : bP * B.q1 ≤ aP * B.q2 := by nlinarith
  by_contra hlt
  have heq : aP * B.q2 = bP * B.q1 := by omega
  rcases hcop.dvd_of_dvd_mul_right ⟨bP, by rw [heq, mul_comm]⟩ with ⟨c, hc⟩
  have hbc : bP = B.q2 * c := by
    have hq1_ne : B.q1 ≠ 0 := by have := B.hq1_pos; omega
    have : B.q1 * (B.q2 * c) = B.q1 * bP := by
      calc B.q1 * (B.q2 * c) = (B.q1 * c) * B.q2 := by ring
        _ = aP * B.q2 := by rw [← hc]
        _ = B.q1 * bP := by rw [heq, mul_comm]
    exact (Nat.mul_right_inj hq1_ne).mp this.symm
  have hk_eq : aP + bP = (B.q1 + B.q2) * c := by rw [hc, hbc]; ring
  have hc0 : c = 0 := by nlinarith [hk27, hM29, hk_eq]
  have : aP + bP = 0 := by rw [hk_eq, hc0, mul_zero]
  omega

private lemma check3DLeaf_dM_le_N {N : ℕ} {x : ℝ} (B : OrderedSternBrocotBracket N x)
    (mode aM bM tL tR xmR : ℕ)
    (hmode :
      (mode = 0 ∧ 2 * B.q1 ≤ N ∧ 10 * N < 9 * (B.q1 + B.q2)) ∨
      (mode = 1 ∧ 2 * B.q1 ≤ N ∧ 9 * (B.q1 + B.q2) ≤ 10 * N) ∨
      (mode = 2 ∧ N + 1 ≤ 2 * B.q1 ∧ 10 * N < 9 * (B.q1 + B.q2)) ∨
      (mode = 3 ∧ N + 1 ≤ 2 * B.q1 ∧ 9 * (B.q1 + B.q2) ≤ 10 * N))
    (ht1 : scaleT * aM ≤ (aM + bM) * tL)
    (htL : (tL : ℝ) ≤ (scaleT : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))))
    (htR : (scaleT : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))) ≤ (tR : ℝ))
    (hxmR_def : xmR = (aM + bM) * tR - scaleT * aM)
    (hok1 :
      (if !(Nat.ble 2 mode) then
        (Nat.beq aM 0 && (Nat.beq bM 1 || Nat.beq bM 2)) ||
        Nat.ble (xmR + tR) scaleT || Nat.ble xmR (2 * tL) ||
        (Nat.beq (mode % 2) 1 && Nat.ble (10 * xmR) (9 * scaleT))
      else
        (Nat.beq aM 0 && Nat.beq bM 1) || (Nat.beq aM 1 && Nat.beq bM 2) ||
        Nat.ble (xmR + tR) scaleT ||
        (Nat.beq (mode % 2) 1 && Nat.ble (10 * xmR) (9 * scaleT))) = true) :
    (bM : ℤ) * (B.q1 : ℤ) - (aM : ℤ) * (B.q2 : ℤ) ≤ N := by
  have hscT_pos : (0 : ℝ) < scaleT := by unfold scaleT; norm_num
  have hM_pos : (0 : ℝ) < (B.q1 : ℝ) + (B.q2 : ℝ) := by
    have := B.hq1_pos; have := B.hq1_lt_q2; positivity
  set θ : ℝ := (B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))
  have htL_le_R : tL ≤ tR := by exact_mod_cast (le_trans htL htR)
  have h1sub_M : (1 - θ) * ((B.q1 : ℝ) + (B.q2 : ℝ)) = (B.q2 : ℝ) := by
    dsimp [θ]; rw [sub_mul, div_mul_cancel₀ _ hM_pos.ne']; ring
  have h2th_M : 2 * θ * ((B.q1 : ℝ) + (B.q2 : ℝ)) = 2 * (B.q1 : ℝ) := by
    dsimp [θ]; rw [mul_assoc, div_mul_cancel₀ _ hM_pos.ne']
  have hdM_eq : (bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ) =
      (((aM + bM : ℕ) : ℝ) * θ - (aM : ℝ)) * ((B.q1 : ℝ) + (B.q2 : ℝ)) := by
    dsimp [θ]; rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hM_pos.ne']; push_cast; ring
  have hxmR : (xmR : ℝ) = ((aM + bM : ℕ) : ℝ) * (tR : ℝ) - (scaleT : ℝ) * (aM : ℝ) := by
    rw [hxmR_def, Nat.cast_sub (le_trans ht1 (Nat.mul_le_mul_left (aM + bM) htL_le_R))]
    push_cast; ring
  have hxm_le : (scaleT : ℝ) * (((aM + bM : ℕ) : ℝ) * θ - (aM : ℝ)) ≤ (xmR : ℝ) := by
    have hk_mul : ((aM + bM : ℕ) : ℝ) * ((scaleT : ℝ) * θ) ≤ ((aM + bM : ℕ) : ℝ) * (tR : ℝ) :=
      mul_le_mul_of_nonneg_left htR (Nat.cast_nonneg (aM + bM))
    linarith
  rcases hmode with ⟨rfl, h2q1, _⟩ | ⟨rfl, h2q1, h9⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, h9⟩
  · norm_num at hok1
    rcases hok1 with (⟨ha0, hb12⟩ | hsum) | h2t
    · rcases hb12 with hb1 | hb2
      · subst ha0 hb1; omega
      · subst ha0 hb2; omega
    · have hleR : (xmR : ℝ) + (tR : ℝ) ≤ (scaleT : ℝ) := by exact_mod_cast hsum
      have hth : ((aM + bM : ℕ) : ℝ) * θ - (aM : ℝ) ≤ 1 - θ :=
        le_of_mul_le_mul_left (by linarith) hscT_pos
      have hq2N : (B.q2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast B.hq2_le
      have hR : (bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ) ≤ (N : ℝ) := by
        rw [hdM_eq]; linarith [mul_le_mul_of_nonneg_right hth hM_pos.le, h1sub_M]
      exact_mod_cast hR
    · have hleR : (xmR : ℝ) ≤ 2 * (tL : ℝ) := by exact_mod_cast h2t
      have hth : ((aM + bM : ℕ) : ℝ) * θ - (aM : ℝ) ≤ 2 * θ :=
        le_of_mul_le_mul_left (by linarith) hscT_pos
      have h2q1N : 2 * (B.q1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2q1
      have hR : (bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ) ≤ (N : ℝ) := by
        rw [hdM_eq]; linarith [mul_le_mul_of_nonneg_right hth hM_pos.le, h2th_M]
      exact_mod_cast hR
  · norm_num at hok1
    rcases hok1 with ((⟨ha0, hb12⟩ | hsum) | h2t) | hbig
    · rcases hb12 with hb1 | hb2
      · subst ha0 hb1; omega
      · subst ha0 hb2; omega
    · have hleR : (xmR : ℝ) + (tR : ℝ) ≤ (scaleT : ℝ) := by exact_mod_cast hsum
      have hth : ((aM + bM : ℕ) : ℝ) * θ - (aM : ℝ) ≤ 1 - θ :=
        le_of_mul_le_mul_left (by linarith) hscT_pos
      have hq2N : (B.q2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast B.hq2_le
      have hR : (bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ) ≤ (N : ℝ) := by
        rw [hdM_eq]; linarith [mul_le_mul_of_nonneg_right hth hM_pos.le, h1sub_M]
      exact_mod_cast hR
    · have hleR : (xmR : ℝ) ≤ 2 * (tL : ℝ) := by exact_mod_cast h2t
      have hth : ((aM + bM : ℕ) : ℝ) * θ - (aM : ℝ) ≤ 2 * θ :=
        le_of_mul_le_mul_left (by linarith) hscT_pos
      have h2q1N : 2 * (B.q1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2q1
      have hR : (bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ) ≤ (N : ℝ) := by
        rw [hdM_eq]; linarith [mul_le_mul_of_nonneg_right hth hM_pos.le, h2th_M]
      exact_mod_cast hR
    · have hleR : 10 * (xmR : ℝ) ≤ 9 * (scaleT : ℝ) := by exact_mod_cast hbig
      have hth : 10 * (((aM + bM : ℕ) : ℝ) * θ - (aM : ℝ)) ≤ 9 :=
        le_of_mul_le_mul_left (by linarith) hscT_pos
      have hN9 : 9 * ((B.q1 : ℝ) + (B.q2 : ℝ)) ≤ 10 * (N : ℝ) := by exact_mod_cast h9
      have hR : (bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ) ≤ (N : ℝ) := by
        rw [hdM_eq]; linarith [mul_le_mul_of_nonneg_right hth hM_pos.le]
      exact_mod_cast hR
  · norm_num at hok1
    rcases hok1 with (⟨ha0, hb1⟩ | ⟨ha1, hb2⟩) | hsum
    · subst ha0 hb1; have := B.hq1_lt_q2; have := B.hq2_le; omega
    · subst ha1 hb2; have := B.hq1_lt_q2; have := B.hq2_le; omega
    · have hleR : (xmR : ℝ) + (tR : ℝ) ≤ (scaleT : ℝ) := by exact_mod_cast hsum
      have hth : ((aM + bM : ℕ) : ℝ) * θ - (aM : ℝ) ≤ 1 - θ :=
        le_of_mul_le_mul_left (by linarith) hscT_pos
      have hq2N : (B.q2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast B.hq2_le
      have hR : (bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ) ≤ (N : ℝ) := by
        rw [hdM_eq]; linarith [mul_le_mul_of_nonneg_right hth hM_pos.le, h1sub_M]
      exact_mod_cast hR
  · norm_num at hok1
    rcases hok1 with ((⟨ha0, hb1⟩ | ⟨ha1, hb2⟩) | hsum) | hbig
    · subst ha0 hb1; have := B.hq1_lt_q2; have := B.hq2_le; omega
    · subst ha1 hb2; have := B.hq1_lt_q2; have := B.hq2_le; omega
    · have hleR : (xmR : ℝ) + (tR : ℝ) ≤ (scaleT : ℝ) := by exact_mod_cast hsum
      have hth : ((aM + bM : ℕ) : ℝ) * θ - (aM : ℝ) ≤ 1 - θ :=
        le_of_mul_le_mul_left (by linarith) hscT_pos
      have hq2N : (B.q2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast B.hq2_le
      have hR : (bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ) ≤ (N : ℝ) := by
        rw [hdM_eq]; linarith [mul_le_mul_of_nonneg_right hth hM_pos.le, h1sub_M]
      exact_mod_cast hR
    · have hleR : 10 * (xmR : ℝ) ≤ 9 * (scaleT : ℝ) := by exact_mod_cast hbig
      have hth : 10 * (((aM + bM : ℕ) : ℝ) * θ - (aM : ℝ)) ≤ 9 :=
        le_of_mul_le_mul_left (by linarith) hscT_pos
      have hN9 : 9 * ((B.q1 : ℝ) + (B.q2 : ℝ)) ≤ 10 * (N : ℝ) := by exact_mod_cast h9
      have hR : (bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ) ≤ (N : ℝ) := by
        rw [hdM_eq]; linarith [mul_le_mul_of_nonneg_right hth hM_pos.le]
      exact_mod_cast hR

private lemma check3DLeaf_dP_le_N {N : ℕ} {x : ℝ} (B : OrderedSternBrocotBracket N x)
    (mode aP bP tL tR xpL : ℕ) (hk1 : 1 ≤ aP + bP)
    (hmode :
      (mode = 0 ∧ 2 * B.q1 ≤ N ∧ 10 * N < 9 * (B.q1 + B.q2)) ∨
      (mode = 1 ∧ 2 * B.q1 ≤ N ∧ 9 * (B.q1 + B.q2) ≤ 10 * N) ∨
      (mode = 2 ∧ N + 1 ≤ 2 * B.q1 ∧ 10 * N < 9 * (B.q1 + B.q2)) ∨
      (mode = 3 ∧ N + 1 ≤ 2 * B.q1 ∧ 9 * (B.q1 + B.q2) ≤ 10 * N))
    (ht2 : (aP + bP) * tR ≤ scaleT * aP)
    (htL : (tL : ℝ) ≤ (scaleT : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))))
    (htR : (scaleT : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))) ≤ (tR : ℝ))
    (hxpL_def : xpL = scaleT * aP - (aP + bP) * tL)
    (hok2 :
      (if !(Nat.ble 2 mode) then
        (Nat.beq aP 1 && (Nat.beq bP 0 || Nat.beq bP 1)) ||
        Nat.ble (xpL + tL) scaleT || Nat.ble xpL (2 * tL) ||
        (Nat.beq (mode % 2) 1 && Nat.ble (10 * xpL) (9 * scaleT))
      else
        (Nat.beq aP 1 && (Nat.beq bP 0 || Nat.beq bP 1)) ||
        (Nat.beq aP 2 && Nat.beq bP 2) ||
        Nat.ble (xpL + tL) scaleT ||
        (Nat.beq (mode % 2) 1 && Nat.ble (10 * xpL) (9 * scaleT))) = true) :
    (aP : ℤ) * (B.q2 : ℤ) - (bP : ℤ) * (B.q1 : ℤ) ≤ N := by
  have hscT_pos : (0 : ℝ) < scaleT := by unfold scaleT; norm_num
  have hM_pos : (0 : ℝ) < (B.q1 : ℝ) + (B.q2 : ℝ) := by
    have := B.hq1_pos; have := B.hq1_lt_q2; positivity
  set θ : ℝ := (B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))
  have htL_le_R : tL ≤ tR := by exact_mod_cast (le_trans htL htR)
  have h1sub_M : (1 - θ) * ((B.q1 : ℝ) + (B.q2 : ℝ)) = (B.q2 : ℝ) := by
    dsimp [θ]; rw [sub_mul, div_mul_cancel₀ _ hM_pos.ne']; ring
  have h2th_M : 2 * θ * ((B.q1 : ℝ) + (B.q2 : ℝ)) = 2 * (B.q1 : ℝ) := by
    dsimp [θ]; rw [mul_assoc, div_mul_cancel₀ _ hM_pos.ne']
  have hdP_eq : (aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ) =
      ((aP : ℝ) - ((aP + bP : ℕ) : ℝ) * θ) * ((B.q1 : ℝ) + (B.q2 : ℝ)) := by
    dsimp [θ]; rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hM_pos.ne']; push_cast; ring
  have hxpL : (xpL : ℝ) = (scaleT : ℝ) * (aP : ℝ) - ((aP + bP : ℕ) : ℝ) * (tL : ℝ) := by
    rw [hxpL_def, Nat.cast_sub (le_trans (Nat.mul_le_mul_left (aP + bP) htL_le_R) ht2)]
    push_cast; ring
  have hxp_le : (scaleT : ℝ) * ((aP : ℝ) - ((aP + bP : ℕ) : ℝ) * θ) ≤ (xpL : ℝ) := by
    have hk_mul : ((aP + bP : ℕ) : ℝ) * (tL : ℝ) ≤ ((aP + bP : ℕ) : ℝ) * ((scaleT : ℝ) * θ) :=
      mul_le_mul_of_nonneg_left htL (Nat.cast_nonneg (aP + bP))
    linarith
  have hk1R : (1 : ℝ) ≤ ((aP + bP : ℕ) : ℝ) := by exact_mod_cast hk1
  have hkm1 : (((aP + bP : ℕ) : ℝ) - 1) * (tL : ℝ) ≤
      (((aP + bP : ℕ) : ℝ) - 1) * ((scaleT : ℝ) * θ) :=
    mul_le_mul_of_nonneg_left htL (sub_nonneg.mpr hk1R)
  rcases hmode with ⟨rfl, h2q1, _⟩ | ⟨rfl, h2q1, h9⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, h9⟩
  · norm_num at hok2
    rcases hok2 with (⟨ha1, hb01⟩ | hsum) | h2t
    · rcases hb01 with hb0 | hb1
      · subst ha1 hb0; have := B.hq2_le; omega
      · subst ha1 hb1; have := B.hq2_le; omega
    · have hleR : (xpL : ℝ) + (tL : ℝ) ≤ (scaleT : ℝ) := by exact_mod_cast hsum
      have hth : (aP : ℝ) - ((aP + bP : ℕ) : ℝ) * θ ≤ 1 - θ :=
        le_of_mul_le_mul_left (by linarith) hscT_pos
      have hq2N : (B.q2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast B.hq2_le
      have hR : (aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ) ≤ (N : ℝ) := by
        rw [hdP_eq]; linarith [mul_le_mul_of_nonneg_right hth hM_pos.le, h1sub_M]
      exact_mod_cast hR
    · have hleR : (xpL : ℝ) ≤ 2 * (tL : ℝ) := by exact_mod_cast h2t
      have hth : (aP : ℝ) - ((aP + bP : ℕ) : ℝ) * θ ≤ 2 * θ :=
        le_of_mul_le_mul_left (by linarith) hscT_pos
      have h2q1N : 2 * (B.q1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2q1
      have hR : (aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ) ≤ (N : ℝ) := by
        rw [hdP_eq]; linarith [mul_le_mul_of_nonneg_right hth hM_pos.le, h2th_M]
      exact_mod_cast hR
  · norm_num at hok2
    rcases hok2 with ((⟨ha1, hb01⟩ | hsum) | h2t) | hbig
    · rcases hb01 with hb0 | hb1
      · subst ha1 hb0; have := B.hq2_le; omega
      · subst ha1 hb1; have := B.hq2_le; omega
    · have hleR : (xpL : ℝ) + (tL : ℝ) ≤ (scaleT : ℝ) := by exact_mod_cast hsum
      have hth : (aP : ℝ) - ((aP + bP : ℕ) : ℝ) * θ ≤ 1 - θ :=
        le_of_mul_le_mul_left (by linarith) hscT_pos
      have hq2N : (B.q2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast B.hq2_le
      have hR : (aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ) ≤ (N : ℝ) := by
        rw [hdP_eq]; linarith [mul_le_mul_of_nonneg_right hth hM_pos.le, h1sub_M]
      exact_mod_cast hR
    · have hleR : (xpL : ℝ) ≤ 2 * (tL : ℝ) := by exact_mod_cast h2t
      have hth : (aP : ℝ) - ((aP + bP : ℕ) : ℝ) * θ ≤ 2 * θ :=
        le_of_mul_le_mul_left (by linarith) hscT_pos
      have h2q1N : 2 * (B.q1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2q1
      have hR : (aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ) ≤ (N : ℝ) := by
        rw [hdP_eq]; linarith [mul_le_mul_of_nonneg_right hth hM_pos.le, h2th_M]
      exact_mod_cast hR
    · have hleR : 10 * (xpL : ℝ) ≤ 9 * (scaleT : ℝ) := by exact_mod_cast hbig
      have hth : 10 * ((aP : ℝ) - ((aP + bP : ℕ) : ℝ) * θ) ≤ 9 :=
        le_of_mul_le_mul_left (by linarith) hscT_pos
      have hN9 : 9 * ((B.q1 : ℝ) + (B.q2 : ℝ)) ≤ 10 * (N : ℝ) := by exact_mod_cast h9
      have hR : (aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ) ≤ (N : ℝ) := by
        rw [hdP_eq]; linarith [mul_le_mul_of_nonneg_right hth hM_pos.le]
      exact_mod_cast hR
  · norm_num at hok2
    rcases hok2 with (⟨ha1, hb01⟩ | ⟨ha2, hb2⟩) | hsum
    · rcases hb01 with hb0 | hb1
      · subst ha1 hb0; have := B.hq2_le; omega
      · subst ha1 hb1; have := B.hq2_le; omega
    · subst ha2 hb2; have := B.hq2_le; omega
    · have hleR : (xpL : ℝ) + (tL : ℝ) ≤ (scaleT : ℝ) := by exact_mod_cast hsum
      have hth : (aP : ℝ) - ((aP + bP : ℕ) : ℝ) * θ ≤ 1 - θ :=
        le_of_mul_le_mul_left (by linarith) hscT_pos
      have hq2N : (B.q2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast B.hq2_le
      have hR : (aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ) ≤ (N : ℝ) := by
        rw [hdP_eq]; linarith [mul_le_mul_of_nonneg_right hth hM_pos.le, h1sub_M]
      exact_mod_cast hR
  · norm_num at hok2
    rcases hok2 with ((⟨ha1, hb01⟩ | ⟨ha2, hb2⟩) | hsum) | hbig
    · rcases hb01 with hb0 | hb1
      · subst ha1 hb0; have := B.hq2_le; omega
      · subst ha1 hb1; have := B.hq2_le; omega
    · subst ha2 hb2; have := B.hq2_le; omega
    · have hleR : (xpL : ℝ) + (tL : ℝ) ≤ (scaleT : ℝ) := by exact_mod_cast hsum
      have hth : (aP : ℝ) - ((aP + bP : ℕ) : ℝ) * θ ≤ 1 - θ :=
        le_of_mul_le_mul_left (by linarith) hscT_pos
      have hq2N : (B.q2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast B.hq2_le
      have hR : (aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ) ≤ (N : ℝ) := by
        rw [hdP_eq]; linarith [mul_le_mul_of_nonneg_right hth hM_pos.le, h1sub_M]
      exact_mod_cast hR
    · have hleR : 10 * (xpL : ℝ) ≤ 9 * (scaleT : ℝ) := by exact_mod_cast hbig
      have hth : 10 * ((aP : ℝ) - ((aP + bP : ℕ) : ℝ) * θ) ≤ 9 :=
        le_of_mul_le_mul_left (by linarith) hscT_pos
      have hN9 : 9 * ((B.q1 : ℝ) + (B.q2 : ℝ)) ≤ 10 * (N : ℝ) := by exact_mod_cast h9
      have hR : (aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ) ≤ (N : ℝ) := by
        rw [hdP_eq]; linarith [mul_le_mul_of_nonneg_right hth hM_pos.le]
      exact_mod_cast hR

private lemma check3DLeaf_harmonic_finish {N : ℕ} (hN28 : 28 ≤ N) {x y : ℝ}
    (B : OrderedSternBrocotBracket N x)
    (mode aM bM aP bP delta tL tR xmL xmR xpL xpR uM uP rhsL rhsR : ℕ)
    (hmode :
      (mode = 0 ∧ 2 * B.q1 ≤ N ∧ 10 * N < 9 * (B.q1 + B.q2)) ∨
      (mode = 1 ∧ 2 * B.q1 ≤ N ∧ 9 * (B.q1 + B.q2) ≤ 10 * N) ∨
      (mode = 2 ∧ N + 1 ≤ 2 * B.q1 ∧ 10 * N < 9 * (B.q1 + B.q2)) ∨
      (mode = 3 ∧ N + 1 ≤ 2 * B.q1 ∧ 9 * (B.q1 + B.q2) ≤ 10 * N))
    (hdelta_cast : (delta : ℝ) = (aP : ℝ) * (bM : ℝ) - (aM : ℝ) * (bP : ℝ))
    (htL : (tL : ℝ) ≤ (scaleT : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))))
    (htR : (scaleT : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))) ≤ (tR : ℝ))
    (hxmL_eq : (xmL : ℝ) = ((aM + bM : ℕ) : ℝ) * (tL : ℝ) - (scaleT : ℝ) * (aM : ℝ))
    (hxmR_eq : (xmR : ℝ) = ((aM + bM : ℕ) : ℝ) * (tR : ℝ) - (scaleT : ℝ) * (aM : ℝ))
    (hxpL_eq : (xpL : ℝ) = (scaleT : ℝ) * (aP : ℝ) - ((aP + bP : ℕ) : ℝ) * (tL : ℝ))
    (hxpR_eq : (xpR : ℝ) = (scaleT : ℝ) * (aP : ℝ) - ((aP + bP : ℕ) : ℝ) * (tR : ℝ))
    (hrhsL_def : rhsL = 5 * scaleU * (xmL * uM + xpL * uP))
    (hrhsR_def : rhsR = 5 * scaleU * (xmR * uM + xpR * uP))
    (hdM1 : 1 ≤ (bM : ℤ) * (B.q1 : ℤ) - (aM : ℤ) * (B.q2 : ℤ))
    (hdMN : (bM : ℤ) * (B.q1 : ℤ) - (aM : ℤ) * (B.q2 : ℤ) ≤ N)
    (hdP1 : 1 ≤ (aP : ℤ) * (B.q2 : ℤ) - (bP : ℤ) * (B.q1 : ℤ))
    (hdPN : (aP : ℤ) * (B.q2 : ℤ) - (bP : ℤ) * (B.q1 : ℤ) ≤ N)
    (huM_bound : nearestIntDist ((aM : ℝ) * ((B.q2 : ℝ) * y) + (bM : ℝ) * (-(B.q1 : ℝ) * y)) ≤
      (uM : ℝ) / (scaleU : ℝ))
    (huP_bound : nearestIntDist ((aP : ℝ) * ((B.q2 : ℝ) * y) + (bP : ℝ) * (-(B.q1 : ℝ) * y)) ≤
      (uP : ℝ) / (scaleU : ℝ))
    (hok :
      (if Nat.beq mode 0 then
        Nat.ble (13 * 27 * delta * uM * uP * scaleT) (29 * rhsL) &&
        Nat.ble (13 * 27 * delta * uM * uP * scaleT) (29 * rhsR)
      else if Nat.beq mode 1 then
        Nat.ble (13 * delta * uM * uP * scaleT) rhsL &&
        Nat.ble (13 * delta * uM * uP * scaleT) rhsR
      else if Nat.beq mode 2 then
        (Nat.ble (26 * tR * delta * uM * uP) rhsL && Nat.ble (26 * tR * delta * uM * uP) rhsR) ||
        (Nat.ble (13 * 27 * delta * uM * uP * scaleT) (29 * rhsL) &&
         Nat.ble (13 * 27 * delta * uM * uP * scaleT) (29 * rhsR))
      else
        Nat.ble (26 * tR * delta * uM * uP) rhsL && Nat.ble (26 * tR * delta * uM * uP) rhsR) = true) :
    13 * ((N : ℝ) + 1) * uniformLittlewoodMinNat N x y ≤ 5 := by
  have hscT_pos : (0 : ℝ) < scaleT := by unfold scaleT; norm_num
  have hscU_pos : (0 : ℝ) < scaleU := by unfold scaleU; norm_num
  have hM_pos : (0 : ℝ) < (B.q1 : ℝ) + (B.q2 : ℝ) := by
    have := B.hq1_pos; have := B.hq1_lt_q2; positivity
  set θ : ℝ := (B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))
  set XM : ℝ := (scaleT : ℝ) * (((aM + bM : ℕ) : ℝ) * θ - (aM : ℝ))
  set XP : ℝ := (scaleT : ℝ) * ((aP : ℝ) - ((aP + bP : ℕ) : ℝ) * θ)
  have hdM_XM : (scaleT : ℝ) * ((bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ)) =
      XM * ((B.q1 : ℝ) + (B.q2 : ℝ)) := by
    dsimp [XM, θ]
    have h1 : (((aM + bM : ℕ) : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))) - (aM : ℝ)) *
        ((B.q1 : ℝ) + (B.q2 : ℝ)) = (bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ) := by
      rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hM_pos.ne']; push_cast; ring
    linear_combination -(scaleT : ℝ) * h1
  have hdP_XP : (scaleT : ℝ) * ((aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ)) =
      XP * ((B.q1 : ℝ) + (B.q2 : ℝ)) := by
    dsimp [XP, θ]
    have h1 : ((aP : ℝ) - ((aP + bP : ℕ) : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ)))) *
        ((B.q1 : ℝ) + (B.q2 : ℝ)) = (aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ) := by
      rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hM_pos.ne']; push_cast; ring
    linear_combination -(scaleT : ℝ) * h1
  have hharm := harmonic_bound_of_upper B aM bM aP bP hdM1 hdMN hdP1 hdPN
    huM_bound huP_bound (by rw [← hdelta_cast]; exact Nat.cast_nonneg delta)
  set G : ℝ := XM * (uM : ℝ) + XP * (uP : ℝ)
  set V : ℝ := uniformLittlewoodMinNat N x y
  have hV0 : 0 ≤ V := uniformLittlewoodMinNat_nonneg N x y
  have hXM_pos : 0 < XM := by
    have hd1 : (1 : ℝ) ≤ (bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ) := by exact_mod_cast hdM1
    have hpos : 0 < XM * ((B.q1 : ℝ) + (B.q2 : ℝ)) := by
      linarith [hdM_XM, mul_le_mul_of_nonneg_left hd1 hscT_pos.le]
    exact pos_of_mul_pos_left hpos hM_pos.le
  have hXP_pos : 0 < XP := by
    have hd1 : (1 : ℝ) ≤ (aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ) := by exact_mod_cast hdP1
    have hpos : 0 < XP * ((B.q1 : ℝ) + (B.q2 : ℝ)) := by
      linarith [hdP_XP, mul_le_mul_of_nonneg_left hd1 hscT_pos.le]
    exact pos_of_mul_pos_left hpos hM_pos.le
  have hG_nonneg : 0 ≤ G := by dsimp [G]; positivity
  have hharm_scaled :
      ((B.q1 : ℝ) + (B.q2 : ℝ)) * (scaleU : ℝ) * G * V ≤
        (scaleT : ℝ) * (delta : ℝ) * (uM : ℝ) * (uP : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hharm
      (show (0 : ℝ) ≤ (scaleT : ℝ) * (scaleU : ℝ) ^ 2 by positivity)
    have hlhs : ((scaleT : ℝ) * (scaleU : ℝ) ^ 2) *
        ((((aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ)) * ((uP : ℝ) / (scaleU : ℝ)) +
          ((bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ)) * ((uM : ℝ) / (scaleU : ℝ))) * V) =
        ((B.q1 : ℝ) + (B.q2 : ℝ)) * (scaleU : ℝ) * G * V := by
      have huP_mul : (scaleU : ℝ) * ((uP : ℝ) / (scaleU : ℝ)) = (uP : ℝ) :=
        mul_div_cancel₀ _ hscU_pos.ne'
      have huM_mul : (scaleU : ℝ) * ((uM : ℝ) / (scaleU : ℝ)) = (uM : ℝ) :=
        mul_div_cancel₀ _ hscU_pos.ne'
      dsimp [G]
      linear_combination
        ((scaleT : ℝ) * (scaleU : ℝ) * ((aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ)) * V) * huP_mul +
        ((scaleT : ℝ) * (scaleU : ℝ) * ((bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ)) * V) * huM_mul +
        ((scaleU : ℝ) * (uP : ℝ) * V) * hdP_XP +
        ((scaleU : ℝ) * (uM : ℝ) * V) * hdM_XM
    have hrhs : ((scaleT : ℝ) * (scaleU : ℝ) ^ 2) *
        (((aP : ℝ) * (bM : ℝ) - (aM : ℝ) * (bP : ℝ)) * ((uM : ℝ) / (scaleU : ℝ)) *
          ((uP : ℝ) / (scaleU : ℝ))) =
        (scaleT : ℝ) * (delta : ℝ) * (uM : ℝ) * (uP : ℝ) := by
      rw [← hdelta_cast]; field_simp [hscU_pos.ne']
    linarith
  have hg_aff : ∀ (A C : ℝ), A ≤ C * (rhsL : ℝ) → A ≤ C * (rhsR : ℝ) →
      A ≤ C * (5 * (scaleU : ℝ) * G) := by
    intro A C hAL hAR
    have hrhsL : (rhsL : ℝ) = 5 * (scaleU : ℝ) *
        ((((aM : ℝ) + (bM : ℝ)) * (tL : ℝ) - (scaleT : ℝ) * (aM : ℝ)) * (uM : ℝ) +
          ((scaleT : ℝ) * (aP : ℝ) - ((aP : ℝ) + (bP : ℝ)) * (tL : ℝ)) * (uP : ℝ)) := by
      rw [hrhsL_def]; push_cast; rw [hxmL_eq, hxpL_eq]; push_cast; ring
    have hrhsR : (rhsR : ℝ) = 5 * (scaleU : ℝ) *
        ((((aM : ℝ) + (bM : ℝ)) * (tR : ℝ) - (scaleT : ℝ) * (aM : ℝ)) * (uM : ℝ) +
          ((scaleT : ℝ) * (aP : ℝ) - ((aP : ℝ) + (bP : ℝ)) * (tR : ℝ)) * (uP : ℝ)) := by
      rw [hrhsR_def]; push_cast; rw [hxmR_eq, hxpR_eq]; push_cast; ring
    rcases eq_or_lt_of_le (le_trans htL htR) with hEq | hLt
    · have ht_eq : (scaleT : ℝ) * θ = (tL : ℝ) := le_antisymm (htR.trans hEq.symm.le) htL
      have hG_eq : 5 * (scaleU : ℝ) * G = (rhsL : ℝ) := by
        rw [hrhsL]; dsimp [G, XM, XP]; push_cast
        linear_combination
          (5 * (scaleU : ℝ) * (((aM : ℝ) + (bM : ℝ)) * (uM : ℝ) - ((aP : ℝ) + (bP : ℝ)) * (uP : ℝ))) * ht_eq
      rwa [hG_eq]
    · have hdiff : 0 < (tR : ℝ) - (tL : ℝ) := sub_pos.mpr hLt
      set lam : ℝ := ((scaleT : ℝ) * θ - (tL : ℝ)) / ((tR : ℝ) - (tL : ℝ))
      have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr htL) hdiff.le
      have hlam1 : 0 ≤ 1 - lam := by
        have : 1 - lam = ((tR : ℝ) - (scaleT : ℝ) * θ) / ((tR : ℝ) - (tL : ℝ)) := by
          dsimp [lam]; field_simp [hdiff.ne']; ring
        rw [this]; exact div_nonneg (sub_nonneg.mpr htR) hdiff.le
      have ht_comb : (scaleT : ℝ) * θ = (1 - lam) * (tL : ℝ) + lam * (tR : ℝ) := by
        dsimp [lam]; field_simp [hdiff.ne']; ring
      have hG_comb : 5 * (scaleU : ℝ) * G = (1 - lam) * (rhsL : ℝ) + lam * (rhsR : ℝ) := by
        rw [hrhsL, hrhsR]; dsimp [G, XM, XP]; push_cast
        linear_combination
          (5 * (scaleU : ℝ) * (((aM : ℝ) + (bM : ℝ)) * (uM : ℝ) - ((aP : ℝ) + (bP : ℝ)) * (uP : ℝ))) * ht_comb
      have hC_comb : C * (5 * (scaleU : ℝ) * G) = (1 - lam) * (C * (rhsL : ℝ)) + lam * (C * (rhsR : ℝ)) := by
        rw [hG_comb]; ring
      have hA_comb : (1 - lam) * A + lam * A = A := by ring
      linarith [mul_le_mul_of_nonneg_left hAL hlam1, mul_le_mul_of_nonneg_left hAR hlam0]
  by_cases hG0 : G = 0
  · have huM0 : (uM : ℝ) = 0 := by
      have h1 : 0 ≤ XM * (uM : ℝ) := by positivity
      have h2 : 0 ≤ XP * (uP : ℝ) := by positivity
      have h3 : XM * (uM : ℝ) = 0 := by dsimp [G] at hG0; linarith
      exact (mul_eq_zero.mp h3).resolve_left hXM_pos.ne'
    have hYm0 : nearestIntDist ((aM : ℝ) * ((B.q2 : ℝ) * y) + (bM : ℝ) * (-(B.q1 : ℝ) * y)) = 0 := by
      rw [huM0, zero_div] at huM_bound
      exact le_antisymm huM_bound (nearestIntDist_nonneg _)
    have habsM1 : 1 ≤ Int.natAbs ((aM : ℤ) * (B.q2 : ℤ) - (bM : ℤ) * (B.q1 : ℤ)) := by omega
    have habsMN : Int.natAbs ((aM : ℤ) * (B.q2 : ℤ) - (bM : ℤ) * (B.q1 : ℤ)) ≤ N := by omega
    have hVM := B.min_le_lattice y aM bM habsM1 habsMN
    rw [hYm0, mul_zero] at hVM
    have hV_zero : V = 0 := le_antisymm hVM hV0
    change 13 * ((N : ℝ) + 1) * V ≤ 5
    rw [hV_zero, mul_zero]; norm_num
  · have hG_pos : 0 < G := lt_of_le_of_ne hG_nonneg (Ne.symm hG0)
    have h29_27 : 10 * N < 9 * (B.q1 + B.q2) → 29 * ((N : ℝ) + 1) ≤ 27 * ((B.q1 : ℝ) + (B.q2 : ℝ)) := by
      intro h10
      have := B.hsum_gt
      have hnat : 29 * (N + 1) ≤ 27 * (B.q1 + B.q2) := by omega
      exact_mod_cast hnat
    have hbranchB :
        13 * 27 * (delta : ℝ) * (uM : ℝ) * (uP : ℝ) * (scaleT : ℝ) ≤
          29 * (5 * (scaleU : ℝ) * G) →
        29 * ((N : ℝ) + 1) ≤ 27 * ((B.q1 : ℝ) + (B.q2 : ℝ)) →
        13 * ((N : ℝ) + 1) * V ≤ 5 := by
      intro hcertB hNM
      have hpos : 0 < 29 * (scaleU : ℝ) * G := by positivity
      have hmul : (29 * (scaleU : ℝ) * G) * (13 * ((N : ℝ) + 1) * V) ≤
          (29 * (scaleU : ℝ) * G) * 5 := by
        have h1 : 29 * ((N : ℝ) + 1) * (13 * (scaleU : ℝ) * G * V) ≤
            27 * ((B.q1 : ℝ) + (B.q2 : ℝ)) * (13 * (scaleU : ℝ) * G * V) :=
          mul_le_mul_of_nonneg_right hNM (by positivity)
        have h2 := mul_le_mul_of_nonneg_left hharm_scaled (show (0 : ℝ) ≤ 27 * 13 by norm_num)
        linarith
      exact le_of_mul_le_mul_left hmul hpos
    have hbranchA :
        26 * (tR : ℝ) * (delta : ℝ) * (uM : ℝ) * (uP : ℝ) ≤ 5 * (scaleU : ℝ) * G →
        N + 1 ≤ 2 * B.q1 →
        13 * ((N : ℝ) + 1) * V ≤ 5 := by
      intro hcertA h2q1
      have hpos : 0 < (scaleT : ℝ) * (scaleU : ℝ) * G := by positivity
      have hq1_tR : (scaleT : ℝ) * (B.q1 : ℝ) ≤ (tR : ℝ) * ((B.q1 : ℝ) + (B.q2 : ℝ)) := by
        rwa [mul_div_assoc', div_le_iff₀ hM_pos] at htR
      have hN_tR : 13 * ((N : ℝ) + 1) * (scaleT : ℝ) ≤ 26 * (tR : ℝ) * ((B.q1 : ℝ) + (B.q2 : ℝ)) := by
        have h2q1R : (N : ℝ) + 1 ≤ 2 * (B.q1 : ℝ) := by exact_mod_cast h2q1
        linarith [mul_le_mul_of_nonneg_left h2q1R (show (0 : ℝ) ≤ 13 * (scaleT : ℝ) by positivity),
          mul_le_mul_of_nonneg_left hq1_tR (show (0 : ℝ) ≤ 26 by norm_num)]
      have hmul : ((scaleT : ℝ) * (scaleU : ℝ) * G) * (13 * ((N : ℝ) + 1) * V) ≤
          ((scaleT : ℝ) * (scaleU : ℝ) * G) * 5 := by
        have h1 : (13 * ((N : ℝ) + 1) * (scaleT : ℝ)) * ((scaleU : ℝ) * G * V) ≤
            (26 * (tR : ℝ) * ((B.q1 : ℝ) + (B.q2 : ℝ))) * ((scaleU : ℝ) * G * V) :=
          mul_le_mul_of_nonneg_right hN_tR (by positivity)
        have h2 : 26 * (tR : ℝ) * (((B.q1 : ℝ) + (B.q2 : ℝ)) * (scaleU : ℝ) * G * V) ≤
            26 * (tR : ℝ) * ((scaleT : ℝ) * (delta : ℝ) * (uM : ℝ) * (uP : ℝ)) :=
          mul_le_mul_of_nonneg_left hharm_scaled (by positivity)
        linarith [h1, h2, mul_le_mul_of_nonneg_left hcertA hscT_pos.le]
      exact le_of_mul_le_mul_left hmul hpos
    rcases hmode with ⟨rfl, _, h10⟩ | ⟨rfl, _, _⟩ | ⟨rfl, h2q1, h10⟩ | ⟨rfl, h2q1, _⟩
    · rw [ite_true_eq_then (by decide)] at hok
      rcases Bool.and_eq_true_iff.mp hok with ⟨hok1, hok2⟩
      have hcL : 13 * 27 * (delta : ℝ) * (uM : ℝ) * (uP : ℝ) * (scaleT : ℝ) ≤ 29 * (rhsL : ℝ) := by
        exact_mod_cast ble_true_le hok1
      have hcR : 13 * 27 * (delta : ℝ) * (uM : ℝ) * (uP : ℝ) * (scaleT : ℝ) ≤ 29 * (rhsR : ℝ) := by
        exact_mod_cast ble_true_le hok2
      exact hbranchB (hg_aff _ 29 hcL hcR) (h29_27 h10)
    · rw [ite_false_eq_else (by decide), ite_true_eq_then (by decide)] at hok
      rcases Bool.and_eq_true_iff.mp hok with ⟨hok1, hok2⟩
      have hcL : 13 * (delta : ℝ) * (uM : ℝ) * (uP : ℝ) * (scaleT : ℝ) ≤ 1 * (rhsL : ℝ) := by
        simpa using (show (13 * delta * uM * uP * scaleT : ℝ) ≤ (rhsL : ℝ) from
          by exact_mod_cast ble_true_le hok1)
      have hcR : 13 * (delta : ℝ) * (uM : ℝ) * (uP : ℝ) * (scaleT : ℝ) ≤ 1 * (rhsR : ℝ) := by
        simpa using (show (13 * delta * uM * uP * scaleT : ℝ) ≤ (rhsR : ℝ) from
          by exact_mod_cast ble_true_le hok2)
      have hcert := hg_aff _ 1 hcL hcR
      have hNM : (N : ℝ) + 1 ≤ (B.q1 : ℝ) + (B.q2 : ℝ) := by
        have := B.hsum_gt; exact_mod_cast (by omega : N + 1 ≤ B.q1 + B.q2)
      have hpos : 0 < (scaleU : ℝ) * G := by positivity
      have hmul : ((scaleU : ℝ) * G) * (13 * ((N : ℝ) + 1) * V) ≤ ((scaleU : ℝ) * G) * 5 := by
        have h1 : ((N : ℝ) + 1) * (13 * (scaleU : ℝ) * G * V) ≤
            ((B.q1 : ℝ) + (B.q2 : ℝ)) * (13 * (scaleU : ℝ) * G * V) :=
          mul_le_mul_of_nonneg_right hNM (by positivity)
        have h2 := mul_le_mul_of_nonneg_left hharm_scaled (show (0 : ℝ) ≤ 13 by norm_num)
        linarith
      exact le_of_mul_le_mul_left hmul hpos
    · rw [ite_false_eq_else (by decide), ite_false_eq_else (by decide), ite_true_eq_then (by decide)] at hok
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hok
      rcases hok with ⟨hAL, hAR⟩ | ⟨hBL, hBR⟩
      · have hcL : 26 * (tR : ℝ) * (delta : ℝ) * (uM : ℝ) * (uP : ℝ) ≤ 1 * (rhsL : ℝ) := by
          simpa using (show (26 * tR * delta * uM * uP : ℝ) ≤ (rhsL : ℝ) from
            by exact_mod_cast ble_true_le hAL)
        have hcR : 26 * (tR : ℝ) * (delta : ℝ) * (uM : ℝ) * (uP : ℝ) ≤ 1 * (rhsR : ℝ) := by
          simpa using (show (26 * tR * delta * uM * uP : ℝ) ≤ (rhsR : ℝ) from
            by exact_mod_cast ble_true_le hAR)
        have hcert := hg_aff _ 1 hcL hcR
        rw [one_mul] at hcert
        exact hbranchA hcert h2q1
      · have hcL : 13 * 27 * (delta : ℝ) * (uM : ℝ) * (uP : ℝ) * (scaleT : ℝ) ≤ 29 * (rhsL : ℝ) := by
          exact_mod_cast ble_true_le hBL
        have hcR : 13 * 27 * (delta : ℝ) * (uM : ℝ) * (uP : ℝ) * (scaleT : ℝ) ≤ 29 * (rhsR : ℝ) := by
          exact_mod_cast ble_true_le hBR
        exact hbranchB (hg_aff _ 29 hcL hcR) (h29_27 h10)
    · rw [ite_false_eq_else (by decide), ite_false_eq_else (by decide), ite_false_eq_else (by decide)] at hok
      rcases Bool.and_eq_true_iff.mp hok with ⟨hok1, hok2⟩
      have hcL : 26 * (tR : ℝ) * (delta : ℝ) * (uM : ℝ) * (uP : ℝ) ≤ 1 * (rhsL : ℝ) := by
        simpa using (show (26 * tR * delta * uM * uP : ℝ) ≤ (rhsL : ℝ) from
          by exact_mod_cast ble_true_le hok1)
      have hcR : 26 * (tR : ℝ) * (delta : ℝ) * (uM : ℝ) * (uP : ℝ) ≤ 1 * (rhsR : ℝ) := by
        simpa using (show (26 * tR * delta * uM * uP : ℝ) ≤ (rhsR : ℝ) from
          by exact_mod_cast ble_true_le hok2)
      have hcert := hg_aff _ 1 hcL hcR
      rw [one_mul] at hcert
      exact hbranchA hcert h2q1

private lemma check3DLeaf_sound {N : ℕ} (hN28 : 28 ≤ N) {x y : ℝ}
    (B : OrderedSternBrocotBracket N x) (hcop : Nat.Coprime B.q1 B.q2)
    (mode : ℕ)
    (hmode :
      (mode = 0 ∧ 2 * B.q1 ≤ N ∧ 10 * N < 9 * (B.q1 + B.q2)) ∨
      (mode = 1 ∧ 2 * B.q1 ≤ N ∧ 9 * (B.q1 + B.q2) ≤ 10 * N) ∨
      (mode = 2 ∧ N + 1 ≤ 2 * B.q1 ∧ 10 * N < 9 * (B.q1 + B.q2)) ∨
      (mode = 3 ∧ N + 1 ≤ 2 * B.q1 ∧ 9 * (B.q1 + B.q2) ≤ 10 * N))
    {u0 eps : ℝ}
    (hmap : ∀ (a b : ℕ),
      nearestIntDist ((a : ℝ) * ((B.q2 : ℝ) * y) + (b : ℝ) * (-(B.q1 : ℝ) * y)) =
        nearestIntDist (((a + b : ℕ) : ℝ) * u0 +
          (((a + b : ℕ) : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))) - (a : ℝ)) * eps))
    {tL tR uL uR eL eR w : ℕ}
    (htL : (tL : ℝ) ≤ (scaleT : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))))
    (htR : (scaleT : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))) ≤ (tR : ℝ))
    (huL : (uL : ℝ) ≤ (scaleU : ℝ) * u0) (huR : (scaleU : ℝ) * u0 ≤ (uR : ℝ))
    (heL : (eL : ℝ) ≤ (scaleE : ℝ) * (eps + 1 / 2))
    (heR : (scaleE : ℝ) * (eps + 1 / 2) ≤ (eR : ℝ))
    (heMax : eR ≤ scaleE)
    (hok : check3DLeaf mode tL tR uL uR eL eR w = true) :
    13 * ((N : ℝ) + 1) * uniformLittlewoodMinNat N x y ≤ 5 := by
  unfold check3DLeaf at hok
  dsimp only at hok
  rcases peel_guard hok with ⟨hc1, hok⟩
  rcases peel_guard hok with ⟨hc2, hok⟩
  rcases peel_guard hok with ⟨hc3, hok⟩
  rcases peel_guard hok with ⟨hc4, hok⟩
  generalize haM_def : (w / 4) % 32 = aM at hc1 hc2 hc3 hc4 hok
  generalize hbM_def : (w / 128) % 32 = bM at hc1 hc2 hc3 hc4 hok
  generalize haP_def : (w / 4096) % 32 = aP at hc1 hc2 hc3 hc4 hok
  generalize hbP_def : (w / 131072) % 32 = bP at hc1 hc2 hc3 hc4 hok
  generalize hmMSh_def : (w / 4194304) % 32 = mMSh at hok
  generalize hmPSh_def : (w / 134217728) % 32 = mPSh at hok
  have hkRange : 1 ≤ aM + bM ∧ aM + bM ≤ 27 ∧ 1 ≤ aP + bP ∧ aP + bP ≤ 27 := by
    simp only [Bool.and_eq_true, Nat.ble_eq] at hc1; omega
  have hΔ1 : aM * bP + 1 ≤ aP * bM := ble_true_le hc2
  have htRange : scaleT * aM ≤ (aM + bM) * tL ∧ (aP + bP) * tR ≤ scaleT * aP := by
    simp only [Bool.and_eq_true, Nat.ble_eq] at hc3; exact hc3
  rcases Bool.and_eq_true_iff.mp hc4 with ⟨hokM, hokP⟩
  set xmL := (aM + bM) * tL - scaleT * aM
  set xmR := (aM + bM) * tR - scaleT * aM
  set xpL := scaleT * aP - (aP + bP) * tL
  set xpR := scaleT * aP - (aP + bP) * tR
  generalize hpM_eq : prodRangeShifted xmL xmR eL eR = pM at hok
  rcases pM with ⟨pLoM, pHiM⟩
  dsimp only at hok
  generalize hpP_eq : prodRangeShifted xpR xpL (scaleE - eR) (scaleE - eL) = pP at hok
  rcases pP with ⟨pLoP, pHiP⟩
  dsimp only at hok
  have hdM1 := check3DLeaf_dM_ge_one hN28 B hcop aM bM tL hkRange.1 hkRange.2.1 htRange.1 htL
  have hdP1 := check3DLeaf_dP_ge_one hN28 B hcop aP bP tR hkRange.2.2.1 hkRange.2.2.2 htRange.2 htR
  have hdMN := check3DLeaf_dM_le_N B mode aM bM tL tR xmR hmode htRange.1 htL htR rfl hokM
  have hdPN := check3DLeaf_dP_le_N B mode aP bP tL tR xpL hkRange.2.2.1 hmode htRange.2 htL htR rfl hokP
  have hscT_pos : (0 : ℝ) < scaleT := by unfold scaleT; norm_num
  have hM_pos : (0 : ℝ) < (B.q1 : ℝ) + (B.q2 : ℝ) := by
    have := B.hq1_pos; have := B.hq1_lt_q2; positivity
  have htL_le_R : tL ≤ tR := by exact_mod_cast (le_trans htL htR)
  have hxmL_eq : (xmL : ℝ) = ((aM + bM : ℕ) : ℝ) * (tL : ℝ) - (scaleT : ℝ) * (aM : ℝ) := by
    dsimp [xmL]; rw [Nat.cast_sub htRange.1]; push_cast; ring
  have hxmR_eq : (xmR : ℝ) = ((aM + bM : ℕ) : ℝ) * (tR : ℝ) - (scaleT : ℝ) * (aM : ℝ) := by
    dsimp [xmR]; rw [Nat.cast_sub (le_trans htRange.1 (Nat.mul_le_mul_left (aM + bM) htL_le_R))]
    push_cast; ring
  have hxpL_eq : (xpL : ℝ) = (scaleT : ℝ) * (aP : ℝ) - ((aP + bP : ℕ) : ℝ) * (tL : ℝ) := by
    dsimp [xpL]; rw [Nat.cast_sub (le_trans (Nat.mul_le_mul_left (aP + bP) htL_le_R) htRange.2)]
    push_cast; ring
  have hxpR_eq : (xpR : ℝ) = (scaleT : ℝ) * (aP : ℝ) - ((aP + bP : ℕ) : ℝ) * (tR : ℝ) := by
    dsimp [xpR]; rw [Nat.cast_sub htRange.2]; push_cast; ring
  set θ : ℝ := (B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))
  set XM : ℝ := (scaleT : ℝ) * (((aM + bM : ℕ) : ℝ) * θ - (aM : ℝ))
  set XP : ℝ := (scaleT : ℝ) * ((aP : ℝ) - ((aP + bP : ℕ) : ℝ) * θ)
  have hXM_lo : (xmL : ℝ) ≤ XM := by
    rw [hxmL_eq]; dsimp [XM]
    linarith [mul_le_mul_of_nonneg_left htL (Nat.cast_nonneg (aM + bM))]
  have hXM_hi : XM ≤ (xmR : ℝ) := by
    rw [hxmR_eq]; dsimp [XM]
    linarith [mul_le_mul_of_nonneg_left htR (Nat.cast_nonneg (aM + bM))]
  have hXP_lo : (xpR : ℝ) ≤ XP := by
    rw [hxpR_eq]; dsimp [XP]
    linarith [mul_le_mul_of_nonneg_left htR (Nat.cast_nonneg (aP + bP))]
  have hXP_hi : XP ≤ (xpL : ℝ) := by
    rw [hxpL_eq]; dsimp [XP]
    linarith [mul_le_mul_of_nonneg_left htL (Nat.cast_nonneg (aP + bP))]
  have hXM_max : XM ≤ (scaleT : ℝ) := by
    have hdM_XM : (scaleT : ℝ) * ((bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ)) =
        XM * ((B.q1 : ℝ) + (B.q2 : ℝ)) := by
      dsimp [XM, θ]
      have h1 : (((aM + bM : ℕ) : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))) - (aM : ℝ)) *
          ((B.q1 : ℝ) + (B.q2 : ℝ)) = (bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ) := by
        rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hM_pos.ne']; push_cast; ring
      linear_combination -(scaleT : ℝ) * h1
    have hdM_le_M : (bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ) ≤ (B.q1 : ℝ) + (B.q2 : ℝ) := by
      have h1 : (bM : ℤ) * (B.q1 : ℤ) - (aM : ℤ) * (B.q2 : ℤ) ≤ (B.q1 : ℤ) + (B.q2 : ℤ) := by
        have := B.hsum_gt; omega
      exact_mod_cast h1
    have hmul : XM * ((B.q1 : ℝ) + (B.q2 : ℝ)) ≤ (scaleT : ℝ) * ((B.q1 : ℝ) + (B.q2 : ℝ)) := by
      linarith [mul_le_mul_of_nonneg_left hdM_le_M hscT_pos.le]
    exact le_of_mul_le_mul_right hmul hM_pos
  have hXP_max : XP ≤ (scaleT : ℝ) := by
    have hdP_XP : (scaleT : ℝ) * ((aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ)) =
        XP * ((B.q1 : ℝ) + (B.q2 : ℝ)) := by
      dsimp [XP, θ]
      have h1 : ((aP : ℝ) - ((aP + bP : ℕ) : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ)))) *
          ((B.q1 : ℝ) + (B.q2 : ℝ)) = (aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ) := by
        rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hM_pos.ne']; push_cast; ring
      linear_combination -(scaleT : ℝ) * h1
    have hdP_le_M : (aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ) ≤ (B.q1 : ℝ) + (B.q2 : ℝ) := by
      have h1 : (aP : ℤ) * (B.q2 : ℤ) - (bP : ℤ) * (B.q1 : ℤ) ≤ (B.q1 : ℤ) + (B.q2 : ℤ) := by
        have := B.hsum_gt; omega
      exact_mod_cast h1
    have hmul : XP * ((B.q1 : ℝ) + (B.q2 : ℝ)) ≤ (scaleT : ℝ) * ((B.q1 : ℝ) + (B.q2 : ℝ)) := by
      linarith [mul_le_mul_of_nonneg_left hdP_le_M hscT_pos.le]
    exact le_of_mul_le_mul_right hmul hM_pos
  have huM_bound : nearestIntDist ((aM : ℝ) * ((B.q2 : ℝ) * y) + (bM : ℝ) * (-(B.q1 : ℝ) * y)) ≤
      ((minNat halfU
        ((maxNat (natAbsDiff (scaleT * ((aM + bM) * uL + 4 * scaleU) + pLoM)
            (scaleT * (mMSh * scaleU + halfE)))
          (natAbsDiff (scaleT * ((aM + bM) * uR + 4 * scaleU) + pHiM)
            (scaleT * (mMSh * scaleU + halfE))) + scaleT - 1) / scaleT) : ℕ) : ℝ) / (scaleU : ℝ) := by
    rw [hmap aM bM]
    have hpM := prodRangeShifted_sound hXM_lo hXM_hi hXM_max heL heR heMax
    rw [hpM_eq] at hpM
    have hE_sub : (scaleE : ℝ) * (eps + 1 / 2) - (halfE : ℝ) = (scaleU : ℝ) * eps := by
      unfold scaleE halfE scaleU; push_cast; ring
    rw [hE_sub] at hpM
    have hub := u_bound_of_shifted_prod (aM + bM) uL uR mMSh pLoM pHiM u0 XM eps huL huR hpM.1 hpM.2
    have hz_eq : ((aM + bM : ℕ) : ℝ) * u0 + (XM / (scaleT : ℝ)) * eps =
        ((aM + bM : ℕ) : ℝ) * u0 +
          (((aM + bM : ℕ) : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))) - (aM : ℝ)) * eps := by
      dsimp [XM, θ]; field_simp [hscT_pos.ne']
    rwa [hz_eq] at hub
  have huP_bound : nearestIntDist ((aP : ℝ) * ((B.q2 : ℝ) * y) + (bP : ℝ) * (-(B.q1 : ℝ) * y)) ≤
      ((minNat halfU
        ((maxNat (natAbsDiff (scaleT * ((aP + bP) * uL + 4 * scaleU) + pLoP)
            (scaleT * (mPSh * scaleU + halfE)))
          (natAbsDiff (scaleT * ((aP + bP) * uR + 4 * scaleU) + pHiP)
            (scaleT * (mPSh * scaleU + halfE))) + scaleT - 1) / scaleT) : ℕ) : ℝ) / (scaleU : ℝ) := by
    rw [hmap aP bP]
    have heL_le_R : eL ≤ eR := by exact_mod_cast (le_trans heL heR)
    have heL_max : eL ≤ scaleE := le_trans heL_le_R heMax
    have he'_lo : ((scaleE - eR : ℕ) : ℝ) ≤ (scaleE : ℝ) - (scaleE : ℝ) * (eps + 1 / 2) := by
      rw [Nat.cast_sub heMax]; linarith
    have he'_hi : (scaleE : ℝ) - (scaleE : ℝ) * (eps + 1 / 2) ≤ ((scaleE - eL : ℕ) : ℝ) := by
      rw [Nat.cast_sub heL_max]; linarith
    have hpP := prodRangeShifted_sound hXP_lo hXP_hi hXP_max he'_lo he'_hi (Nat.sub_le _ _)
    rw [hpP_eq] at hpP
    have hE'_sub : ((scaleE : ℝ) - (scaleE : ℝ) * (eps + 1 / 2)) - (halfE : ℝ) =
        (scaleU : ℝ) * (-eps) := by
      unfold scaleE halfE scaleU; push_cast; ring
    rw [hE'_sub] at hpP
    have hub := u_bound_of_shifted_prod (aP + bP) uL uR mPSh pLoP pHiP u0 XP (-eps) huL huR hpP.1 hpP.2
    have hz_eq : ((aP + bP : ℕ) : ℝ) * u0 + (XP / (scaleT : ℝ)) * (-eps) =
        ((aP + bP : ℕ) : ℝ) * u0 +
          (((aP + bP : ℕ) : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))) - (aP : ℝ)) * eps := by
      dsimp [XP, θ]; field_simp [hscT_pos.ne']; ring
    rwa [hz_eq] at hub
  have hdelta_cast : ((aP * bM - aM * bP : ℕ) : ℝ) = (aP : ℝ) * (bM : ℝ) - (aM : ℝ) * (bP : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  exact check3DLeaf_harmonic_finish hN28 B mode aM bM aP bP (aP * bM - aM * bP) tL tR xmL xmR xpL xpR
    _ _ _ _ hmode hdelta_cast htL htR hxmL_eq hxmR_eq hxpL_eq hxpR_eq rfl rfl
    hdM1 hdMN hdP1 hdPN huM_bound huP_bound hok

private lemma verify3DTree_sound {N : ℕ} (hN28 : 28 ≤ N) {x y : ℝ}
    (B : OrderedSternBrocotBracket N x) (hcop : Nat.Coprime B.q1 B.q2)
    (mode : ℕ)
    (hmode :
      (mode = 0 ∧ 2 * B.q1 ≤ N ∧ 10 * N < 9 * (B.q1 + B.q2)) ∨
      (mode = 1 ∧ 2 * B.q1 ≤ N ∧ 9 * (B.q1 + B.q2) ≤ 10 * N) ∨
      (mode = 2 ∧ N + 1 ≤ 2 * B.q1 ∧ 10 * N < 9 * (B.q1 + B.q2)) ∨
      (mode = 3 ∧ N + 1 ≤ 2 * B.q1 ∧ 9 * (B.q1 + B.q2) ≤ 10 * N))
    {u0 eps : ℝ}
    (hmap : ∀ (a b : ℕ),
      nearestIntDist ((a : ℝ) * ((B.q2 : ℝ) * y) + (b : ℝ) * (-(B.q1 : ℝ) * y)) =
        nearestIntDist (((a + b : ℕ) : ℝ) * u0 +
          (((a + b : ℕ) : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))) - (a : ℝ)) * eps))
    (fuel : List Unit) (ws : WordStream) (tL tR uL uR eL eR : ℕ)
    (htL : (tL : ℝ) ≤ (scaleT : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))))
    (htR : (scaleT : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))) ≤ (tR : ℝ))
    (huL : (uL : ℝ) ≤ (scaleU : ℝ) * u0) (huR : (scaleU : ℝ) * u0 ≤ (uR : ℝ))
    (heL : (eL : ℝ) ≤ (scaleE : ℝ) * (eps + 1 / 2))
    (heR : (scaleE : ℝ) * (eps + 1 / 2) ≤ (eR : ℝ))
    (heMax : eR ≤ scaleE)
    (hok : (verify3DTree fuel mode ws tL tR uL uR eL eR).1 = true) :
    13 * ((N : ℝ) + 1) * uniformLittlewoodMinNat N x y ≤ 5 := by
  induction fuel generalizing ws tL tR uL uR eL eR with
  | nil => simp [verify3DTree] at hok
  | cons _ fs ih =>
    unfold verify3DTree at hok
    dsimp only at hok
    set p := pop32 ws
    set w := p.1
    set ws1 := p.2
    by_cases h1 : Nat.beq (w % 4) 1 = true
    · simp only [h1, ↓reduceIte] at hok
      set tm := if Nat.beq (w / 4) 0 then (tL + tR) / 2 else w / 4
      have hokL : (verify3DTree fs mode ws1 tL tm uL uR eL eR).1 = true := by
        cases hL : (verify3DTree fs mode ws1 tL tm uL uR eL eR).1 <;> simp_all
      simp only [hokL, ↓reduceIte] at hok
      by_cases ht : (scaleT : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))) ≤ (tm : ℝ)
      · exact ih ws1 tL tm uL uR eL eR htL ht huL huR heL heR heMax hokL
      · exact ih (verify3DTree fs mode ws1 tL tm uL uR eL eR).2 tm tR uL uR eL eR
          (le_of_not_ge ht) htR huL huR heL heR heMax hok
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h2 : Nat.beq (w % 4) 2 = true
      · simp only [h2, ↓reduceIte] at hok
        set um := (uL + uR) / 2
        have hokL : (verify3DTree fs mode ws1 tL tR uL um eL eR).1 = true := by
          cases hL : (verify3DTree fs mode ws1 tL tR uL um eL eR).1 <;> simp_all
        simp only [hokL, ↓reduceIte] at hok
        by_cases hu : (scaleU : ℝ) * u0 ≤ (um : ℝ)
        · exact ih ws1 tL tR uL um eL eR htL htR huL hu heL heR heMax hokL
        · exact ih (verify3DTree fs mode ws1 tL tR uL um eL eR).2 tL tR um uR eL eR
            htL htR (le_of_not_ge hu) huR heL heR heMax hok
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases h3 : Nat.beq (w % 4) 3 = true
        · simp only [h3, ↓reduceIte] at hok
          set em := (eL + eR) / 2
          have hokL : (verify3DTree fs mode ws1 tL tR uL uR eL em).1 = true := by
            cases hL : (verify3DTree fs mode ws1 tL tR uL uR eL em).1 <;> simp_all
          simp only [hokL, ↓reduceIte] at hok
          have heL_le_R : eL ≤ eR := by exact_mod_cast (le_trans heL heR)
          have hemMax : em ≤ scaleE := by dsimp [em]; omega
          by_cases he : (scaleE : ℝ) * (eps + 1 / 2) ≤ (em : ℝ)
          · exact ih ws1 tL tR uL uR eL em htL htR huL huR heL he hemMax hokL
          · exact ih (verify3DTree fs mode ws1 tL tR uL uR eL em).2 tL tR uL uR em eR
              htL htR huL huR (le_of_not_ge he) heR heMax hok
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok
          exact check3DLeaf_sound hN28 B hcop mode hmode hmap htL htR huL huR heL heR heMax hok

private lemma verify3DBox_sound {N : ℕ} (hN28 : 28 ≤ N) {x y : ℝ}
    (B : OrderedSternBrocotBracket N x) (hcop : Nat.Coprime B.q1 B.q2)
    (mode tL tR : ℕ) (tree : ChunkTree)
    (hmode :
      (mode = 0 ∧ 2 * B.q1 ≤ N ∧ 10 * N < 9 * (B.q1 + B.q2)) ∨
      (mode = 1 ∧ 2 * B.q1 ≤ N ∧ 9 * (B.q1 + B.q2) ≤ 10 * N) ∨
      (mode = 2 ∧ N + 1 ≤ 2 * B.q1 ∧ 10 * N < 9 * (B.q1 + B.q2)) ∨
      (mode = 3 ∧ N + 1 ≤ 2 * B.q1 ∧ 9 * (B.q1 + B.q2) ≤ 10 * N))
    (htL : (tL : ℝ) ≤ (scaleT : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))))
    (htR : (scaleT : ℝ) * ((B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))) ≤ (tR : ℝ))
    (hok : verify3DBox mode tL tR tree = true) :
    13 * ((N : ℝ) + 1) * uniformLittlewoodMinNat N x y ≤ 5 := by
  rcases exists_u0_eps_for_bracket B y with ⟨u0, eps, hu0, hu1, heps0, heps1, hmap⟩
  have huL : ((0 : ℕ) : ℝ) ≤ (scaleU : ℝ) * u0 := by
    have h1 : (0 : ℝ) ≤ scaleU := Nat.cast_nonneg scaleU
    simpa using mul_nonneg h1 hu0
  have huR : (scaleU : ℝ) * u0 ≤ (halfU : ℝ) := by
    unfold scaleU halfU; norm_num; linarith
  have heL : ((0 : ℕ) : ℝ) ≤ (scaleE : ℝ) * (eps + 1 / 2) := by
    have h1 : (0 : ℝ) ≤ scaleE := Nat.cast_nonneg scaleE
    simpa using mul_nonneg h1 (by linarith)
  have heR : (scaleE : ℝ) * (eps + 1 / 2) ≤ (scaleE : ℝ) := by
    unfold scaleE; norm_num; linarith
  exact verify3DTree_sound hN28 B hcop mode hmode hmap fuel48 (initStream tree)
    tL tR 0 halfU 0 scaleE htL htR huL huR heL heR le_rfl hok

private lemma uniformLittlewoodMinNat_le_5_div_13_of_28_le {N : ℕ} (hN28 : 28 ≤ N) (x y : ℝ) :
    13 * ((N : ℝ) + 1) * uniformLittlewoodMinNat N x y ≤ 5 := by
  let B := orderedSternBrocotBracket N (by omega) x
  have hcop : Nat.Coprime B.q1 B.q2 := orderedSternBrocotBracket_coprime (by omega) x
  set θ : ℝ := (B.q1 : ℝ) / ((B.q1 : ℝ) + (B.q2 : ℝ))
  have hM_pos : (0 : ℝ) < (B.q1 : ℝ) + (B.q2 : ℝ) := by
    have : (1 : ℝ) ≤ B.q1 := by exact_mod_cast B.hq1_pos
    have : (0 : ℝ) ≤ B.q2 := Nat.cast_nonneg B.q2
    linarith
  have ht0 : ((0 : ℕ) : ℝ) ≤ (scaleT : ℝ) * θ := by
    have h1 : (0 : ℝ) ≤ scaleT := Nat.cast_nonneg scaleT
    have hθ0 : 0 ≤ θ := div_nonneg (Nat.cast_nonneg B.q1) hM_pos.le
    simpa using mul_nonneg h1 hθ0
  have htHalf : (scaleT : ℝ) * θ ≤ (halfT : ℝ) := by
    have hq : 2 * (B.q1 : ℝ) ≤ (B.q1 : ℝ) + (B.q2 : ℝ) := by
      have : B.q1 < B.q2 := B.hq1_lt_q2
      have : 2 * B.q1 ≤ B.q1 + B.q2 := by omega
      exact_mod_cast this
    have hθ_half : 2 * θ ≤ 1 := by
      dsimp [θ]; rw [← mul_div_assoc, div_le_one hM_pos]; exact hq
    have hsc : (scaleT : ℝ) = 2 * (halfT : ℝ) := by unfold scaleT halfT; norm_num
    nlinarith [Nat.cast_nonneg (α := ℝ) halfT]
  by_cases hreg : 2 * B.q1 ≤ N
  · by_cases h10 : 10 * N < 9 * (B.q1 + B.q2)
    · exact verify3DBox_sound hN28 B hcop 0 0 halfT regime1aTree
        (Or.inl ⟨rfl, hreg, h10⟩) ht0 htHalf regime1a_cert_ok
    · have h9 : 9 * (B.q1 + B.q2) ≤ 10 * N := not_lt.mp h10
      have hmode1 :
          (1 = 0 ∧ 2 * B.q1 ≤ N ∧ 10 * N < 9 * (B.q1 + B.q2)) ∨
          (1 = 1 ∧ 2 * B.q1 ≤ N ∧ 9 * (B.q1 + B.q2) ≤ 10 * N) ∨
          (1 = 2 ∧ N + 1 ≤ 2 * B.q1 ∧ 10 * N < 9 * (B.q1 + B.q2)) ∨
          (1 = 3 ∧ N + 1 ≤ 2 * B.q1 ∧ 9 * (B.q1 + B.q2) ≤ 10 * N) :=
        Or.inr (Or.inl ⟨rfl, hreg, h9⟩)
      by_cases hs0 : (scaleT : ℝ) * θ ≤ ((614400 : ℕ) : ℝ)
      · exact verify3DBox_sound hN28 B hcop 1 0 614400 regime1bTree_0 hmode1 ht0 hs0
          regime1b_cert_ok_0
      · by_cases hs1 : (scaleT : ℝ) * θ ≤ ((998400 : ℕ) : ℝ)
        · exact verify3DBox_sound hN28 B hcop 1 614400 998400 regime1bTree_1 hmode1
            (le_of_not_ge hs0) hs1 regime1b_cert_ok_1
        · by_cases hs2 : (scaleT : ℝ) * θ ≤ ((1382400 : ℕ) : ℝ)
          · exact verify3DBox_sound hN28 B hcop 1 998400 1382400 regime1bTree_2 hmode1
              (le_of_not_ge hs1) hs2 regime1b_cert_ok_2
          · by_cases hs3 : (scaleT : ℝ) * θ ≤ ((1996800 : ℕ) : ℝ)
            · exact verify3DBox_sound hN28 B hcop 1 1382400 1996800 regime1bTree_3 hmode1
                (le_of_not_ge hs2) hs3 regime1b_cert_ok_3
            · by_cases hs4 : (scaleT : ℝ) * θ ≤ ((2611200 : ℕ) : ℝ)
              · exact verify3DBox_sound hN28 B hcop 1 1996800 2611200 regime1bTree_4 hmode1
                  (le_of_not_ge hs3) hs4 regime1b_cert_ok_4
              · by_cases hs5 : (scaleT : ℝ) * θ ≤ ((2995200 : ℕ) : ℝ)
                · exact verify3DBox_sound hN28 B hcop 1 2611200 2995200 regime1bTree_5 hmode1
                    (le_of_not_ge hs4) hs5 regime1b_cert_ok_5
                · by_cases hs6 : (scaleT : ℝ) * θ ≤ ((3379200 : ℕ) : ℝ)
                  · exact verify3DBox_sound hN28 B hcop 1 2995200 3379200 regime1bTree_6 hmode1
                      (le_of_not_ge hs5) hs6 regime1b_cert_ok_6
                  · have htHalf_eq : ((3993600 : ℕ) : ℝ) = (halfT : ℝ) := by unfold halfT; rfl
                    exact verify3DBox_sound hN28 B hcop 1 3379200 3993600 regime1bTree_7 hmode1
                      (le_of_not_ge hs6) (htHalf_eq ▸ htHalf) regime1b_cert_ok_7
  · have h2q1 : N + 1 ≤ 2 * B.q1 := by omega
    by_cases h10 : 10 * N < 9 * (B.q1 + B.q2)
    · have htThird : (thirdT : ℝ) ≤ (scaleT : ℝ) * θ := by
        have hq : (B.q1 : ℝ) + (B.q2 : ℝ) ≤ 3 * (B.q1 : ℝ) := by
          have := B.hq2_le
          have : B.q1 + B.q2 ≤ 3 * B.q1 := by omega
          exact_mod_cast this
        have hθ_third : 1 ≤ 3 * θ := by
          dsimp [θ]; rw [← mul_div_assoc, one_le_div hM_pos]; exact hq
        have hsc : (scaleT : ℝ) = 3 * (thirdT : ℝ) := by unfold scaleT thirdT; norm_num
        nlinarith [Nat.cast_nonneg (α := ℝ) thirdT]
      exact verify3DBox_sound hN28 B hcop 2 thirdT halfT regime2aTree
        (Or.inr (Or.inr (Or.inl ⟨rfl, h2q1, h10⟩))) htThird htHalf regime2a_cert_ok
    · have h9 : 9 * (B.q1 + B.q2) ≤ 10 * N := not_lt.mp h10
      have ht9_20 : (nineTwentiethsT : ℝ) ≤ (scaleT : ℝ) * θ := by
        have hq : 9 * ((B.q1 : ℝ) + (B.q2 : ℝ)) ≤ 20 * (B.q1 : ℝ) := by
          have : 9 * (B.q1 + B.q2) ≤ 20 * B.q1 := by omega
          exact_mod_cast this
        have hθ_9 : 9 ≤ 20 * θ := by
          dsimp [θ]; rw [← mul_div_assoc, le_div_iff₀ hM_pos]; exact hq
        have hsc : 9 * (scaleT : ℝ) = 20 * (nineTwentiethsT : ℝ) := by
          unfold scaleT nineTwentiethsT; norm_num
        nlinarith [Nat.cast_nonneg (α := ℝ) scaleT]
      exact verify3DBox_sound hN28 B hcop 3 nineTwentiethsT halfT regime2bTree
        (Or.inr (Or.inr (Or.inr ⟨rfl, h2q1, h9⟩))) ht9_20 htHalf regime2b_cert_ok

end InfiniteScale3DSoundness

/-! ## Main Theorems: Exact `5 / 13` Supremum (`Q ≥ 5`) and Sharpened Dirichlet Spectrum -/

/-- **Universal Discrete `5 / (13 (N + 1))` Upper Bound for All `N ≥ 5`**:
For every integer scale `N ≥ 5` and all `(x, y) ∈ ℝ²`,
`min_{1 ≤ q ≤ N} ‖q x‖ · ‖q y‖ ≤ 5 / (13 (N + 1))`. -/
theorem uniformLittlewoodMinNat_le_5_div_13 {N : ℕ} (hN : 5 ≤ N) (x y : ℝ) :
    uniformLittlewoodMinNat N x y ≤ 5 / (13 * ((N : ℝ) + 1)) := by
  have h13 : 13 * ((N : ℝ) + 1) * uniformLittlewoodMinNat N x y ≤ 5 := by
    by_cases h27 : N ≤ 27
    · exact uniformLittlewoodMinNat_le_5_div_13_of_5_le_27 hN h27 x y
    · exact uniformLittlewoodMinNat_le_5_div_13_of_28_le (by omega) x y
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Global Finite-Scale Upper Bound `(5 / 13) · Q / (⌊Q⌋ + 1)` Across All `Q ≥ 5`**:
For every real scale `Q ≥ 5` and all `(x, y) ∈ ℝ²`,
`F_Q(x, y) ≤ (5 / 13) · Q / (⌊Q⌋ + 1)`. -/
theorem uniformLittlewoodScale_le_5_div_13 {Q : ℝ} (hQ : 5 ≤ Q) (x y : ℝ) :
    uniformLittlewoodScale Q x y ≤ (5 / 13) * (Q / ((⌊Q⌋₊ : ℝ) + 1)) := by
  have hQ0 : 0 ≤ Q := by linarith
  have hN5 : 5 ≤ ⌊Q⌋₊ := (Nat.le_floor_iff hQ0).mpr (by norm_num; exact hQ)
  have hmin := uniformLittlewoodMinNat_le_5_div_13 hN5 x y
  unfold uniformLittlewoodScale
  have hmul := mul_le_mul_of_nonneg_left hmin hQ0
  refine hmul.trans_eq ?_
  have hden : ((⌊Q⌋₊ : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hden]

/-- **Strict Global Finite-Scale Bound `F_Q(x, y) < 5 / 13` Across All `Q ≥ 5`**:
For every real scale `Q ≥ 5` and all `(x, y) ∈ ℝ²`, `F_Q(x, y) < 5 / 13`. -/
theorem uniformLittlewoodScale_lt_5_div_13 {Q : ℝ} (hQ : 5 ≤ Q) (x y : ℝ) :
    uniformLittlewoodScale Q x y < 5 / 13 := by
  have hle := uniformLittlewoodScale_le_5_div_13 hQ x y
  have hQ_lt : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
  have hdiv_lt : Q / ((⌊Q⌋₊ : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr hQ_lt
  linarith

/-- **Exact Attainment Along `(1 / 13, 5 / 13)` on `12 ≤ Q < 13`**:
For every `12 ≤ Q < 13`, `F_Q(1 / 13, 5 / 13) = (5 / 169) · Q`, approaching `5 / 13` as `Q → 13⁻`. -/
theorem uniformLittlewoodScale_at_1_div_13_5_div_13 {Q : ℝ} (hQ12 : 12 ≤ Q) (hQ13 : Q < 13) :
    uniformLittlewoodScale Q (1 / 13) (5 / 13) = (5 / 169) * Q := by
  have hQ0 : 0 ≤ Q := by linarith
  have hfloor12 : ⌊Q⌋₊ = 12 := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.floor_lt hQ0).mpr (by norm_num; exact hQ13))
    · exact (Nat.le_floor_iff hQ0).mpr (by norm_num; exact hQ12)
  have hf5 : Nat.fib (2 * 3 - 1) = 5 := by decide
  have hf6 : Nat.fib (2 * 3) = 8 := by decide
  have hf7 : Nat.fib (2 * 3 + 1) = 13 := by decide
  have hcop : IsCoprime (5 : ℤ) (Nat.fib (2 * 3 + 1) : ℤ) := by
    rw [hf7]; exact ⟨-5, 2, by decide⟩
  have hcong : (Nat.fib (2 * 3) : ℤ) * 5 ≡ 1 [ZMOD (Nat.fib (2 * 3 + 1) : ℤ)] := by
    rw [hf6, hf7, Int.modEq_iff_dvd]; exact ⟨-3, by decide⟩
  have hfib := uniformLittlewoodMinNat_fib_rational_eq (r := 3) (by decide) hcop hcong
  rw [hf5, hf7] at hfib
  norm_num at hfib
  unfold uniformLittlewoodScale
  rw [hfloor12, uniformLittlewoodMinNat_comm, hfib]
  ring

/-- **Sharpness of `5 / 13` Across `Q ≥ 5`**:
For every `ε > 0`, there exist `Q ≥ 5` and `(x, y) ∈ ℝ²` such that
`5 / 13 - ε < F_Q(x, y) < 5 / 13`. -/
theorem exists_uniformLittlewoodScale_gt_5_div_13_sub {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℝ, 5 ≤ Q ∧ ∃ x y : ℝ, 5 / 13 - ε < uniformLittlewoodScale Q x y := by
  let δ : ℝ := min (1 / 2) (13 * ε)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_13ε : δ ≤ 13 * ε := min_le_right _ _
  refine ⟨13 - δ, by linarith, 1 / 13, 5 / 13, ?_⟩
  have hval := uniformLittlewoodScale_at_1_div_13_5_div_13 (Q := 13 - δ)
    (by linarith) (by linarith)
  rw [hval]
  linarith

/-- **Odd-Fibonacci Staircase Verification for Steps `r ∈ {1, 2, 3}`**:
For every `1 ≤ r ≤ 3`, every real scale `Q ≥ F_{2r - 1}`, and all `(x, y) ∈ ℝ²`,
`F_Q(x, y) < F_{2r - 1} / F_{2r + 1}` (`1 / 2` for `Q ≥ 1`, `2 / 5` for `Q ≥ 2`, and `5 / 13` for
`Q ≥ 5`). -/
theorem uniformLittlewoodFibonacciStaircase_le_3 {r : ℕ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    {Q : ℝ} (hQ : (Nat.fib (2 * r - 1) : ℝ) ≤ Q) (x y : ℝ) :
    uniformLittlewoodScale Q x y <
      (Nat.fib (2 * r - 1) : ℝ) / (Nat.fib (2 * r + 1) : ℝ) := by
  have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr_cases with rfl | rfl | rfl
  · have hf1 : Nat.fib 1 = 1 := by decide
    have hf3 : Nat.fib 3 = 2 := by decide
    simp only [Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, hf1, hf3, Nat.cast_one,
      Nat.cast_ofNat] at hQ ⊢
    by_cases hQ2 : Q < 2
    · exact ((uniformLittlewoodScale_regime_one_le_lt_two hQ hQ2).1 x y).2
    · exact (uniformLittlewoodScale_lt_two_fifths (not_lt.mp hQ2) x y).trans (by norm_num)
  · have hf3 : Nat.fib 3 = 2 := by decide
    have hf5 : Nat.fib 5 = 5 := by decide
    simp only [Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, hf3, hf5,
      Nat.cast_ofNat] at hQ ⊢
    exact uniformLittlewoodScale_lt_two_fifths hQ x y
  · have hf5 : Nat.fib 5 = 5 := by decide
    have hf7 : Nat.fib 7 = 13 := by decide
    simp only [Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, hf5, hf7,
      Nat.cast_ofNat] at hQ ⊢
    exact uniformLittlewoodScale_lt_5_div_13 hQ x y

/-- **Improved Universal Upper Bound on the Uniform Littlewood Constant (`L(x, y) ≤ 5 / 13`)**:
For every pair `(x, y) ∈ ℝ²`, `L(x, y) ≤ 5 / 13 < 2 / 5`. -/
theorem uniformLittlewoodConstant_le_5_div_13 (x y : ℝ) :
    uniformLittlewoodConstant x y ≤ 5 / 13 := by
  apply uniformLittlewoodConstant_le_of_eventually_le
  filter_upwards [Filter.eventually_ge_atTop (5 : ℝ)] with Q hQ
  exact le_of_lt (uniformLittlewoodScale_lt_5_div_13 hQ x y)

/-- **Vanishing of Uniform Littlewood Superlevel Sets Above `5 / 13`**:
For every `c > 5 / 13`, `E_c = {(x, y) ∈ ℝ² : L(x, y) ≥ c} = ∅`. -/
theorem uniformLittlewood_superlevel_empty_above_5_div_13 {c : ℝ} (hc : 5 / 13 < c) :
    {p : ℝ × ℝ | c ≤ uniformLittlewoodConstant p.1 p.2} = ∅ := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_le]
  exact (uniformLittlewoodConstant_le_5_div_13 x y).trans_lt hc

/-- **Vanishing of Finite-Scale Superlevel Sets `A_Q(c)` for `Q ≥ 5` and `c ≥ 5 / 13`**:
For every `Q ≥ 5` and `c ≥ 5 / 13`, `A_Q(c) = {(x, y) ∈ ℝ² : F_Q(x, y) ≥ c} = ∅`. -/
theorem uniformLittlewoodScale_superlevel_empty_above_5_div_13 {Q c : ℝ}
    (hQ : 5 ≤ Q) (hc : 5 / 13 ≤ c) :
    {p : ℝ × ℝ | c ≤ uniformLittlewoodScale Q p.1 p.2} = ∅ := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_le]
  exact (uniformLittlewoodScale_lt_5_div_13 hQ x y).trans_le hc

/-- **Sharpened `[0, 5 / 13]` Enclosure of the Multiplicative Dirichlet Spectrum `𝕊_UL`**:
`𝕊_UL ⊆ [0, 5 / 13]`, reducing the undetermined upper gap `(2 / (3 + √5), 2 / 5]` of
Schleischitz's Problem 4 (`arXiv:2603.12611v1`, Section 10.1) by `85.31%` (`1 / 65` out of
`0.01803399`). -/
theorem multiplicativeDirichletSpectrum_subset_Icc_5_div_13 :
    multiplicativeDirichletSpectrum ⊆ Set.Icc 0 (5 / 13) := by
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact ⟨uniformLittlewoodConstant_nonneg x y, uniformLittlewoodConstant_le_5_div_13 x y⟩

/-- Every `c > 5 / 13` lies outside the multiplicative Dirichlet spectrum `𝕊_UL`. -/
theorem notMem_multiplicativeDirichletSpectrum_of_5_div_13_lt {c : ℝ} (hc : 5 / 13 < c) :
    c ∉ multiplicativeDirichletSpectrum := by
  intro hmem
  have hle := (multiplicativeDirichletSpectrum_subset_Icc_5_div_13 hmem).2
  linarith

/-- In particular, the step-2 finite-scale supremum `2 / 5` does not belong to `𝕊_UL`. -/
theorem two_fifths_notMem_multiplicativeDirichletSpectrum :
    (2 / 5 : ℝ) ∉ multiplicativeDirichletSpectrum :=
  notMem_multiplicativeDirichletSpectrum_of_5_div_13_lt (by norm_num)

/-- **Sharpened Two-Sided Sandwich for the Multiplicative Dirichlet Spectrum `𝕊_UL`**:
`[0, 2 / (3 + √5)] ⊆ 𝕊_UL ⊆ [0, 5 / 13]` with `2 / (3 + √5) = (3 - √5) / 2`. -/
theorem multiplicativeDirichletSpectrum_5_div_13_sandwich :
    Set.Icc 0 (2 / (3 + Real.sqrt 5)) ⊆ multiplicativeDirichletSpectrum ∧
      multiplicativeDirichletSpectrum ⊆ Set.Icc 0 (5 / 13) ∧
      2 / (3 + Real.sqrt 5) = (3 - Real.sqrt 5) / 2 :=
  ⟨Icc_golden_subset_multiplicativeDirichletSpectrum,
    multiplicativeDirichletSpectrum_subset_Icc_5_div_13,
    goldenLittlewoodConstant_eq⟩

/-- **Zero-Custom-Definition Mathlib-Primitive Parity Theorem for the `5 / 13` Step-3 Bound and
Spectrum Sandwich**:
1. For every `Q ≥ 5` and `(x, y) ∈ ℝ²`,
   `Q · min_{1 ≤ q ≤ ⌊Q⌋} |q x - round (q x)| · |q y - round (q y)| < 5 / 13`,
   and for every `ε > 0` there exist `Q ≥ 5` and `(x, y) ∈ ℝ²` exceeding `5 / 13 - ε`.
2. Globally, every `(x, y) ∈ ℝ²` has uniform Littlewood `limsup` in `[0, 5 / 13]` (extending the
   Cantor level-set attainment on `[0, 2 / (3 + √5)]` with simultaneous Littlewood condition in
   `schleischitz_problem4_continuum_interval_mathlib_primitives` from
   `MultiplicativeDirichletSpectrum.lean`). -/
theorem schleischitz_problem4_step3_mathlib_primitives :
    (∀ Q : ℝ, 5 ≤ Q → ∀ x y : ℝ,
      (if hN : 1 ≤ ⌊Q⌋₊ then
        Q * (Finset.Icc 1 ⌊Q⌋₊).inf' (Finset.nonempty_Icc.mpr hN)
          (fun q : ℕ =>
            |(q : ℝ) * x - (round ((q : ℝ) * x) : ℝ)| *
            |(q : ℝ) * y - (round ((q : ℝ) * y) : ℝ)|)
      else 0) < 5 / 13) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Q : ℝ, 5 ≤ Q ∧ ∃ x y : ℝ,
      5 / 13 - ε <
        (if hN : 1 ≤ ⌊Q⌋₊ then
          Q * (Finset.Icc 1 ⌊Q⌋₊).inf' (Finset.nonempty_Icc.mpr hN)
            (fun q : ℕ =>
              |(q : ℝ) * x - (round ((q : ℝ) * x) : ℝ)| *
              |(q : ℝ) * y - (round ((q : ℝ) * y) : ℝ)|)
        else 0)) ∧
    (∀ x y : ℝ,
      0 ≤ Filter.limsup
        (fun Q : ℝ =>
          if hN : 1 ≤ ⌊Q⌋₊ then
            Q * (Finset.Icc 1 ⌊Q⌋₊).inf' (Finset.nonempty_Icc.mpr hN)
              (fun q : ℕ =>
                |(q : ℝ) * x - (round ((q : ℝ) * x) : ℝ)| *
                |(q : ℝ) * y - (round ((q : ℝ) * y) : ℝ)|)
          else 0)
        Filter.atTop ∧
      Filter.limsup
        (fun Q : ℝ =>
          if hN : 1 ≤ ⌊Q⌋₊ then
            Q * (Finset.Icc 1 ⌊Q⌋₊).inf' (Finset.nonempty_Icc.mpr hN)
              (fun q : ℕ =>
                |(q : ℝ) * x - (round ((q : ℝ) * x) : ℝ)| *
                |(q : ℝ) * y - (round ((q : ℝ) * y) : ℝ)|)
          else 0)
        Filter.atTop ≤ 5 / 13) := by
  have hfun_eq : ∀ Q x y : ℝ,
      (if hN : 1 ≤ ⌊Q⌋₊ then
        Q * (Finset.Icc 1 ⌊Q⌋₊).inf' (Finset.nonempty_Icc.mpr hN)
          (fun q : ℕ =>
            |(q : ℝ) * x - (round ((q : ℝ) * x) : ℝ)| *
            |(q : ℝ) * y - (round ((q : ℝ) * y) : ℝ)|)
      else 0) = uniformLittlewoodScale Q x y := by
    intro Q x y
    unfold uniformLittlewoodScale uniformLittlewoodMinNat nearestIntDist
    split_ifs <;> ring
  refine ⟨?_, ?_, ?_⟩
  · intro Q hQ x y
    rw [hfun_eq]
    exact uniformLittlewoodScale_lt_5_div_13 hQ x y
  · intro ε hε
    rcases exists_uniformLittlewoodScale_gt_5_div_13_sub hε with ⟨Q, hQ, x, y, hgt⟩
    refine ⟨Q, hQ, x, y, ?_⟩
    rwa [hfun_eq]
  · intro x y
    have hfn : (fun Q : ℝ =>
        if hN : 1 ≤ ⌊Q⌋₊ then
          Q * (Finset.Icc 1 ⌊Q⌋₊).inf' (Finset.nonempty_Icc.mpr hN)
            (fun q : ℕ =>
              |(q : ℝ) * x - (round ((q : ℝ) * x) : ℝ)| *
              |(q : ℝ) * y - (round ((q : ℝ) * y) : ℝ)|)
        else 0) = (fun Q : ℝ => uniformLittlewoodScale Q x y) := by
      funext Q; exact hfun_eq Q x y
    rw [hfn]
    exact ⟨uniformLittlewoodConstant_nonneg x y, uniformLittlewoodConstant_le_5_div_13 x y⟩

end TruthMines.LittlewoodConjecture
