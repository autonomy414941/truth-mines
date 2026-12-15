import TruthMines.LehmerMahlerCongruenceBounds.AlternatingResidueClassesAndBarriers
import TruthMines.LehmerMahlerThueAndBiluFreeBounds.CompleteBiluFreeSingleClass

/-!
# 3D Simultaneous Pigeonhole Lifts and Bilu-Free Power-Law Bounds for Two-Class Alternating Lehmer Families

In *On Lehmer's Problem* (`arXiv:2610.33631v1`, October 2026, Theorem 1.3), Piyush Kumar Jha and
R. Thangadurai prove **non-effectively** via Y. Bilu's 2D strict equidistribution theorem that for
any modulus `m` and residue classes `a, b` not matching the six cyclotomic-bearing sign patterns,
`inf_{P ∈ 𝒫_{m, a, b}} M(P) > 1`, without obtaining an explicit general constant (computing only
`c_{5, 4, 2} ≥ (976 / 975)^(1/3)`) and without establishing whether `inf_{P ∈ 𝒫_{m, a, b}} M(P)` can
grow unboundedly with `m`.

This module establishes a general explicit Bilu-free Mahler measure lower bound and
unbounded power-law growth theorem for two-class alternating Lehmer families `𝒫_{m, a, b}`:

1. **`simultaneous_3d_pigeonhole_congruence`**: Define `K := twoClassPigeonholeStep m = ⌊m^(2/3)⌋`
   as the least `K ∈ ℕ` with `m^2 < (K + 1)^3` (so `K^3 ≤ m^2` and `6 K < m` for all `m ≥ 217`).
   For every `m ≥ 2` and `a, e ∈ ℤ`, pigeonhole on `Fin (K + 1)^3 → Fin m × Fin m` yields integers
   `1 ≤ u ≤ K`, `|v| ≤ K`, `|w| ≤ K` with `m ∣ (u a - v)` and `m ∣ (u e - w)`.
2. **`two_class_pigeonhole_lift_eq_of_resultant_zero`**: Combining monic `ℚ[X]` divisibility with
   the reciprocity of `P` (`P.coeff 1 = P.coeff (d - 1)`) and anti-reciprocity of
   `T(X) = (u + v X + w X^2) - X^d (w + v X + u X^2)` eliminates the linear middle term `l₁ X` of
   the degree-2 quotient for every even `d ≥ 4`, forcing `v = u * P.coeff 1` and
   `w = u * (P.coeff 2 - 1)`.
3. **`pigeonhole_two_class_general_mahler_bound` & `pigeonhole_two_class_unbounded_power_law`**:
   * Whenever `m ≥ 217` and `twoClassPigeonholeStep m < twoClassMaxDelta m a b` (which holds for a
     proportion `1 - O(m^(-2/3)) → 1` of all residue pairs `(a, b) mod m`), every `P ∈ 𝒫_{m, a, b}`
     satisfies `(m / (6 K))^d ≤ M(P)^(d + 2)` for even `d ≥ 4`, and across all even `d ≥ 2`:
     `min (max 2 (δ_a - 1)) ((m / (6 K))^(2 / 3)) ≤ intMahlerMeasure P` (`> 1`).
   * Whenever `m ≥ 217` and `twoClassPigeonholeStep m < twoClassOddDelta m a` (`1 - O(m^(-1/3)) → 1`
     of all pairs `(a, b) mod m`), the `d = 2` floor `δ_a - 1` strictly exceeds `(m / (6 K))^(2 / 3)`,
     yielding the **cap-free unbounded power law**
     `((m / (6 K))^(2 / 3)) ≤ intMahlerMeasure P` and `((m^(1/3) / 6)^(2 / 3)) ≤ intMahlerMeasure P`
     across **all** even degrees `d ≥ 2`.
-/

set_option autoImplicit false

open scoped Polynomial
open Polynomial
open TruthMines.LehmerMahlerCongruenceBounds

namespace TruthMines.LehmerMahlerThueAndBiluFreeBounds

/-! ## Pure-`ℕ` cube-root pigeonhole parameter `K = ⌊m^(2 / 3)⌋` and two-class residue distances -/

private lemma exists_sq_lt_succ_cube (m : ℕ) : ∃ K : ℕ, m * m < (K + 1) ^ 3 :=
  ⟨m, by nlinarith⟩

/-- Pure-`ℕ` integer floor `⌊m^(2 / 3)⌋`, defined as the least `K : ℕ` with `m^2 < (K + 1)^3`. -/
def twoClassPigeonholeStep (m : ℕ) : ℕ :=
  Nat.find (exists_sq_lt_succ_cube m)

/-- Distance `δ_a(m, a) = min_{t ∈ ℤ} |a + t m|` of the odd-index residue `a` from `0` modulo `m`. -/
def twoClassOddDelta (m : ℕ) (a : ℤ) : ℕ :=
  (centeredResidue m a).natAbs

/-- Maximum distance `max(min_t |a + t m|, min_t |b - 1 + t m|)` governing two-class nonvanishing. -/
def twoClassMaxDelta (m : ℕ) (a b : ℤ) : ℕ :=
  max (twoClassOddDelta m a) (singleClassDelta m b)

lemma twoClassPigeonholeStep_spec (m : ℕ) :
    m * m < (twoClassPigeonholeStep m + 1) ^ 3 :=
  Nat.find_spec (exists_sq_lt_succ_cube m)

lemma cube_twoClassPigeonholeStep_le {m : ℕ} (hm : 1 ≤ m) :
    (twoClassPigeonholeStep m) ^ 3 ≤ m * m := by
  set K := twoClassPigeonholeStep m
  have hK_pos : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    have hspec := twoClassPigeonholeStep_spec m
    change m * m < (K + 1) ^ 3 at hspec
    rw [hK0] at hspec
    nlinarith
  have hlt_K : K - 1 < Nat.find (exists_sq_lt_succ_cube m) :=
    Nat.sub_lt hK_pos zero_lt_one
  have hmin := Nat.find_min (exists_sq_lt_succ_cube m) hlt_K
  have hsub : K - 1 + 1 = K := by omega
  rw [hsub] at hmin
  exact Nat.le_of_not_lt hmin

lemma twoClassPigeonholeStep_lt_self {m : ℕ} (hm : 2 ≤ m) :
    twoClassPigeonholeStep m < m := by
  set K := twoClassPigeonholeStep m
  have hcube : K ^ 3 ≤ m * m := cube_twoClassPigeonholeStep_le (by omega)
  by_contra hge
  have hm_le : m ≤ K := by omega
  have hm3 : m ^ 3 ≤ K ^ 3 := Nat.pow_le_pow_left hm_le 3
  nlinarith

lemma six_mul_twoClassPigeonholeStep_lt {m : ℕ} (hm : 217 ≤ m) :
    6 * twoClassPigeonholeStep m < m := by
  set K := twoClassPigeonholeStep m
  have hcube : K ^ 3 ≤ m * m := cube_twoClassPigeonholeStep_le (by omega)
  by_contra hge
  have hm_le : m ≤ 6 * K := by omega
  have hm3 : m ^ 3 ≤ (6 * K) ^ 3 := Nat.pow_le_pow_left hm_le 3
  have h216 : (6 * K) ^ 3 = 216 * K ^ 3 := by ring
  nlinarith

lemma thirtySix_le_twoClassPigeonholeStep {m : ℕ} (hm : 217 ≤ m) :
    36 ≤ twoClassPigeonholeStep m := by
  have hspec := twoClassPigeonholeStep_spec m
  set K := twoClassPigeonholeStep m
  by_contra hlt
  have hK35 : K + 1 ≤ 36 := by omega
  have hcube : (K + 1) ^ 3 ≤ 36 ^ 3 := Nat.pow_le_pow_left hK35 3
  nlinarith

/-! ## 3D Simultaneous Dirichlet Pigeonhole Congruence Lemma -/

/-- **3D Simultaneous Dirichlet Pigeonhole Congruence Lemma**:
For every modulus `m ≥ 2` and integers `a, e ∈ ℤ`, setting `K := twoClassPigeonholeStep m`,
there exist integers `1 ≤ u ≤ K`, `|v| ≤ K`, and `|w| ≤ K` such that
`m ∣ (u * a - v)` and `m ∣ (u * e - w)`. -/
theorem simultaneous_3d_pigeonhole_congruence {m : ℕ} (hm : 2 ≤ m) (a e : ℤ) :
    ∃ u v w : ℤ,
      1 ≤ u ∧ u ≤ (twoClassPigeonholeStep m : ℤ) ∧
      |v| ≤ (twoClassPigeonholeStep m : ℤ) ∧
      |w| ≤ (twoClassPigeonholeStep m : ℤ) ∧
      (m : ℤ) ∣ (u * a - v) ∧ (m : ℤ) ∣ (u * e - w) := by
  set K : ℕ := twoClassPigeonholeStep m
  have hK_lt_m : K < m := twoClassPigeonholeStep_lt_self hm
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  let val₁ : Fin (K + 1) × Fin (K + 1) × Fin (K + 1) → ℤ :=
    fun p ↦ ((p.1 : ℕ) : ℤ) * a - ((p.2.1 : ℕ) : ℤ)
  let val₂ : Fin (K + 1) × Fin (K + 1) × Fin (K + 1) → ℤ :=
    fun p ↦ ((p.1 : ℕ) : ℤ) * e - ((p.2.2 : ℕ) : ℤ)
  let f : Fin (K + 1) × Fin (K + 1) × Fin (K + 1) → Fin m × Fin m :=
    fun p ↦
      (⟨(val₁ p % (m : ℤ)).toNat, by
          have := Int.emod_nonneg (val₁ p) hmZ.ne'
          have := Int.emod_lt_of_pos (val₁ p) hmZ
          omega⟩,
       ⟨(val₂ p % (m : ℤ)).toNat, by
          have := Int.emod_nonneg (val₂ p) hmZ.ne'
          have := Int.emod_lt_of_pos (val₂ p) hmZ
          omega⟩)
  have hcard : Fintype.card (Fin m × Fin m) <
      Fintype.card (Fin (K + 1) × Fin (K + 1) × Fin (K + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin]
    have hspec := twoClassPigeonholeStep_spec m
    change m * m < (K + 1) ^ 3 at hspec
    nlinarith
  obtain ⟨p, q, hpq_ne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hdvd₁ : (m : ℤ) ∣
      ((((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ)) * a - (((p.2.1 : ℕ) : ℤ) - ((q.2.1 : ℕ) : ℤ))) := by
    have htoNat : (val₁ p % (m : ℤ)).toNat = (val₁ q % (m : ℤ)).toNat :=
      congrArg (fun x : Fin m × Fin m ↦ x.1.val) hfeq
    have hnn_p := Int.emod_nonneg (val₁ p) hmZ.ne'
    have hnn_q := Int.emod_nonneg (val₁ q) hmZ.ne'
    have hmod_eq : val₁ p % (m : ℤ) = val₁ q % (m : ℤ) := by omega
    refine ⟨val₁ p / (m : ℤ) - val₁ q / (m : ℤ), ?_⟩
    have hp_div := Int.emod_def (val₁ p) (m : ℤ)
    have hq_div := Int.emod_def (val₁ q) (m : ℤ)
    have hdiff : (((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ)) * a -
        (((p.2.1 : ℕ) : ℤ) - ((q.2.1 : ℕ) : ℤ)) = val₁ p - val₁ q := by
      dsimp [val₁]; ring
    rw [hdiff]; linarith
  have hdvd₂ : (m : ℤ) ∣
      ((((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ)) * e - (((p.2.2 : ℕ) : ℤ) - ((q.2.2 : ℕ) : ℤ))) := by
    have htoNat : (val₂ p % (m : ℤ)).toNat = (val₂ q % (m : ℤ)).toNat :=
      congrArg (fun x : Fin m × Fin m ↦ x.2.val) hfeq
    have hnn_p := Int.emod_nonneg (val₂ p) hmZ.ne'
    have hnn_q := Int.emod_nonneg (val₂ q) hmZ.ne'
    have hmod_eq : val₂ p % (m : ℤ) = val₂ q % (m : ℤ) := by omega
    refine ⟨val₂ p / (m : ℤ) - val₂ q / (m : ℤ), ?_⟩
    have hp_div := Int.emod_def (val₂ p) (m : ℤ)
    have hq_div := Int.emod_def (val₂ q) (m : ℤ)
    have hdiff : (((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ)) * e -
        (((p.2.2 : ℕ) : ℤ) - ((q.2.2 : ℕ) : ℤ)) = val₂ p - val₂ q := by
      dsimp [val₂]; ring
    rw [hdiff]; linarith
  have hp1_le : (p.1 : ℕ) ≤ K := Nat.le_of_lt_succ p.1.isLt
  have hq1_le : (q.1 : ℕ) ≤ K := Nat.le_of_lt_succ q.1.isLt
  have hp2_le : (p.2.1 : ℕ) ≤ K := Nat.le_of_lt_succ p.2.1.isLt
  have hq2_le : (q.2.1 : ℕ) ≤ K := Nat.le_of_lt_succ q.2.1.isLt
  have hp3_le : (p.2.2 : ℕ) ≤ K := Nat.le_of_lt_succ p.2.2.isLt
  have hq3_le : (q.2.2 : ℕ) ≤ K := Nat.le_of_lt_succ q.2.2.isLt
  have hp1_ne : (p.1 : ℕ) ≠ (q.1 : ℕ) := by
    intro heq1
    have hsub1 : ((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ) = 0 := by omega
    rw [hsub1, zero_mul, zero_sub, dvd_neg] at hdvd₁ hdvd₂
    have heq2 : (p.2.1 : ℕ) = (q.2.1 : ℕ) := by
      by_contra hne2
      rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
      · have hdvd₁' : (m : ℤ) ∣ (((q.2.1 : ℕ) : ℤ) - ((p.2.1 : ℕ) : ℤ)) := by
          convert dvd_neg.mpr hdvd₁ using 1; ring
        have hle := Int.le_of_dvd (by omega) hdvd₁'
        omega
      · have hle := Int.le_of_dvd (by omega) hdvd₁
        omega
    have heq3 : (p.2.2 : ℕ) = (q.2.2 : ℕ) := by
      by_contra hne3
      rcases lt_or_gt_of_ne hne3 with hlt3 | hgt3
      · have hdvd₂' : (m : ℤ) ∣ (((q.2.2 : ℕ) : ℤ) - ((p.2.2 : ℕ) : ℤ)) := by
          convert dvd_neg.mpr hdvd₂ using 1; ring
        have hle := Int.le_of_dvd (by omega) hdvd₂'
        omega
      · have hle := Int.le_of_dvd (by omega) hdvd₂
        omega
    exact hpq_ne (Prod.ext (Fin.ext heq1) (Prod.ext (Fin.ext heq2) (Fin.ext heq3)))
  rcases lt_or_gt_of_ne hp1_ne with hlt | hgt
  · refine ⟨((q.1 : ℕ) : ℤ) - ((p.1 : ℕ) : ℤ),
      ((q.2.1 : ℕ) : ℤ) - ((p.2.1 : ℕ) : ℤ),
      ((q.2.2 : ℕ) : ℤ) - ((p.2.2 : ℕ) : ℤ),
      by omega, by omega, ?_, ?_, ?_, ?_⟩
    · rw [abs_le]; constructor <;> omega
    · rw [abs_le]; constructor <;> omega
    · convert dvd_neg.mpr hdvd₁ using 1; ring
    · convert dvd_neg.mpr hdvd₂ using 1; ring
  · refine ⟨((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ),
      ((p.2.1 : ℕ) : ℤ) - ((q.2.1 : ℕ) : ℤ),
      ((p.2.2 : ℕ) : ℤ) - ((q.2.2 : ℕ) : ℤ),
      by omega, by omega, ?_, ?_, hdvd₁, hdvd₂⟩
    · rw [abs_le]; constructor <;> omega
    · rw [abs_le]; constructor <;> omega

/-! ## Reciprocity-powered degree-2 quotient elimination for `T_{d, u, v, w}` (`d ≥ 4` even) -/

private lemma two_class_lift_deg_and_coeffs (u v w : ℤ) {d : ℕ} (hd4 : 4 ≤ d) :
    let T : ℤ[X] := (C u + C v * X + C w * X ^ 2) - X ^ d * (C w + C v * X + C u * X ^ 2)
    T.natDegree ≤ d + 2 ∧ T.coeff 0 = u ∧ T.coeff 1 = v ∧ T.coeff 2 = w ∧
      T.coeff (d + 1) = -v ∧ T.coeff (d + 2) = -u := by
  intro T
  have hexp : T = C u * X ^ 0 + C v * X ^ 1 + C w * X ^ 2 +
      C (-w) * X ^ d + C (-v) * X ^ (d + 1) + C (-u) * X ^ (d + 2) := by
    dsimp [T]
    have hd1 : X ^ (d + 1) = (X ^ d : ℤ[X]) * X := by rw [pow_succ]
    have hd2 : X ^ (d + 2) = (X ^ d : ℤ[X]) * X ^ 2 := by rw [pow_add]
    rw [hd1, hd2, pow_zero, pow_one]
    simp only [map_neg]
    ring
  have hdeg : T.natDegree ≤ d + 2 := by
    rw [hexp]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
            · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
            · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
          · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
        · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
      · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])
  have hcoeff : ∀ n : ℕ, T.coeff n =
      (if n = 0 then u else 0) + (if n = 1 then v else 0) + (if n = 2 then w else 0) +
      (if n = d then -w else 0) + (if n = d + 1 then -v else 0) + (if n = d + 2 then -u else 0) := by
    intro n
    rw [hexp]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  refine ⟨hdeg, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcoeff, ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    ring
  · rw [hcoeff, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    ring
  · rw [hcoeff, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true rfl),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    ring
  · rw [hcoeff, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    ring
  · rw [hcoeff, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    ring

/-- **Reciprocity-Powered Two-Class Quotient Classification (`d ≥ 4`)**:
If `P` is an `IsLehmerCandidate` of degree `d ≥ 4`, `1 ≤ u`, and `Res(P, T_{d, u, v, w}) = 0`,
then reciprocity `P.coeff 1 = P.coeff (d - 1)` forces the quadratic quotient to be `u (1 - X^2)`,
giving `v = u * P.coeff 1` and `w = u * (P.coeff 2 - 1)`. -/
theorem two_class_pigeonhole_lift_eq_of_resultant_zero {P : ℤ[X]} {u v w : ℤ}
    (hP : IsLehmerCandidate P) (hd4 : 4 ≤ P.natDegree) (hu : 1 ≤ u)
    (hres0 : P.resultant
      ((C u + C v * X + C w * X ^ 2) - X ^ P.natDegree * (C w + C v * X + C u * X ^ 2))
      P.natDegree (P.natDegree + 2) = 0) :
    v = u * P.coeff 1 ∧ w = u * (P.coeff 2 - 1) := by
  let φQ := Int.castRingHom ℚ
  let φC := Int.castRingHom ℂ
  set d : ℕ := P.natDegree
  set T : ℤ[X] := (C u + C v * X + C w * X ^ 2) - X ^ d * (C w + C v * X + C u * X ^ 2)
  obtain ⟨hTdeg, hT0, hT1, hT2, hTd1, hTd2⟩ := two_class_lift_deg_and_coeffs u v w hd4
  have hprod : ((((P.map φC).roots).map (T.map φC).eval).prod : ℂ) = 0 := by
    rw [← complex_resultant_eq_prod_eval_of_monic P T (d + 2) hP.monic hTdeg, hres0, Int.cast_zero]
  rw [Multiset.prod_eq_zero_iff] at hprod
  rcases Multiset.mem_map.mp hprod with ⟨α, hαroot, hTα⟩
  have hPα : (P.map φC).eval α = 0 := (mem_roots (hP.monic.map φC).ne_zero).mp hαroot
  have hPQ_irred : Irreducible (P.map φQ) :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hP.monic).mp hP.irreducible
  have hdvdQ : P.map φQ ∣ T.map φQ := by
    by_contra hndvd
    rcases hPQ_irred.coprime_iff_not_dvd.mpr hndvd with ⟨A, B, hAB⟩
    have hABC := congrArg (fun F : ℚ[X] ↦ (F.map (algebraMap ℚ ℂ)).eval α) hAB
    have hmapP : (P.map φQ).map (algebraMap ℚ ℂ) = P.map φC := by rw [Polynomial.map_map]; congr 1
    have hmapT : (T.map φQ).map (algebraMap ℚ ℂ) = T.map φC := by rw [Polynomial.map_map]; congr 1
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, hmapP, hmapT,
      eval_add, eval_mul, eval_one, hPα, hTα, mul_zero, add_zero] at hABC
    exact zero_ne_one hABC
  rcases hdvdQ with ⟨L, hL⟩
  have hTQ_deg : (T.map φQ).natDegree = d + 2 := by
    refine le_antisymm (natDegree_map_le.trans hTdeg) (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [coeff_map, hTd2]
    simp only [φQ, eq_intCast]
    exact_mod_cast (show -u ≠ 0 by omega)
  have hL_ne : L ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hL; rw [hL, natDegree_zero] at hTQ_deg; omega
  have hL_deg : L.natDegree = 2 := by
    have hmul := Polynomial.natDegree_mul (hP.monic.map φQ).ne_zero hL_ne
    rw [← hL, hTQ_deg, hP.monic.natDegree_map φQ] at hmul
    omega
  have hL_form : L = C (L.coeff 0) + C (L.coeff 1) * X + C (L.coeff 2) * X ^ 2 := by
    ext i
    rcases i with _ | _ | _ | i
    · simp
    · simp
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : L.natDegree < i + 3)]
      simp
  have hL0 : L.coeff 0 = (u : ℚ) := by
    have hc0 := congrArg (fun F : ℚ[X] ↦ F.coeff 0) hL
    simp only [mul_coeff_zero, coeff_map, hP.coeff_zero_eq_one, eq_intCast,
      Int.cast_one, one_mul] at hc0
    rw [hT0] at hc0
    exact hc0.symm
  have hL2 : L.coeff 2 = -(u : ℚ) := by
    have hld : (T.map φQ).leadingCoeff = (P.map φQ).leadingCoeff * L.leadingCoeff := by
      rw [hL, Polynomial.leadingCoeff_mul]
    rw [← Polynomial.coeff_natDegree, hTQ_deg, coeff_map, hTd2,
      (hP.monic.map φQ).leadingCoeff, one_mul, ← Polynomial.coeff_natDegree, hL_deg] at hld
    simpa [φQ] using hld.symm
  have hmul_expand : (P.map φQ) * L =
      C (u : ℚ) * (P.map φQ) + C (L.coeff 1) * ((P.map φQ) * X) +
        C (-(u : ℚ)) * (((P.map φQ) * X) * X) := by
    conv_lhs => rw [hL_form, hL0, hL2]
    ring
  have hc1_eq : (v : ℚ) = (u : ℚ) * (P.coeff 1 : ℚ) + L.coeff 1 := by
    have hc1 := congrArg (fun F : ℚ[X] ↦ F.coeff 1) (hL.trans hmul_expand)
    have hX2_c1 : (((P.map φQ) * X) * X).coeff 1 = 0 := by
      change (((P.map φQ) * X) * X).coeff (0 + 1) = 0
      rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_X_zero]
    rw [coeff_map, hT1, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
      Polynomial.coeff_mul_X (P.map φQ) 0, hX2_c1] at hc1
    simp only [coeff_map, hP.coeff_zero_eq_one, φQ, eq_intCast, Int.cast_one, mul_one,
      mul_zero, add_zero] at hc1
    exact hc1
  have hcd1_eq : -(v : ℚ) = L.coeff 1 - (u : ℚ) * (P.coeff (d - 1) : ℚ) := by
    have hcd1 := congrArg (fun F : ℚ[X] ↦ F.coeff (d + 1)) (hL.trans hmul_expand)
    have hd_sub : d + 1 = (d - 1) + 1 + 1 := by omega
    have hX2_cd1 : (((P.map φQ) * X) * X).coeff (d + 1) = (P.coeff (d - 1) : ℚ) := by
      rw [hd_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_X, coeff_map]
      rfl
    have hX1_cd1 : ((P.map φQ) * X).coeff (d + 1) = 1 := by
      rw [Polynomial.coeff_mul_X, coeff_map]
      have : P.coeff d = 1 := by simpa [d] using hP.monic.leadingCoeff
      simp [this, φQ]
    have hX0_cd1 : (P.map φQ).coeff (d + 1) = 0 := by
      rw [coeff_map, coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < d + 1), map_zero]
    rw [coeff_map, hTd1, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
      hX0_cd1, hX1_cd1, hX2_cd1] at hcd1
    simp only [φQ, eq_intCast, Int.cast_neg] at hcd1
    linarith
  have hrec1 : P.coeff 1 = P.coeff (d - 1) := hP.reciprocal 1 (by omega)
  have hL1_zero : L.coeff 1 = 0 := by
    rw [← hrec1] at hcd1_eq
    linarith
  have hvQ : (v : ℚ) = (u : ℚ) * (P.coeff 1 : ℚ) := by linarith
  have hvZ : v = u * P.coeff 1 := by exact_mod_cast hvQ
  have hL_eq : L = ((C u * (1 - X ^ 2) : ℤ[X]).map φQ) := by
    rw [hL_form, hL0, hL1_zero, hL2]
    have hrhs : ((C u * (1 - X ^ 2) : ℤ[X]).map φQ) = C (u : ℚ) * (1 - X ^ 2) := by simp [φQ]
    rw [hrhs, map_zero, map_neg]
    ring
  rw [hL_eq, ← Polynomial.map_mul] at hL
  have hTZ : T = P * (C u * (1 - X ^ 2)) := Polynomial.map_injective φQ φQ.injective_int hL
  have hwZ : w = u * (P.coeff 2 - 1) := by
    have hc2 := congrArg (fun F : ℤ[X] ↦ F.coeff 2) hTZ
    have hrw : P * (C u * (1 - X ^ 2)) = C u * P - C u * ((P * X) * X) := by ring
    have hX2_c2 : ((P * X) * X).coeff 2 = P.coeff 0 := by
      change ((P * X) * X).coeff (0 + 1 + 1) = P.coeff 0
      rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_X]
    rw [hT2, hrw, coeff_sub, coeff_C_mul, coeff_C_mul, hX2_c2, hP.coeff_zero_eq_one] at hc2
    linarith
  exact ⟨hvZ, hwZ⟩

/-! ## Explicit Bilu-free two-class Mahler measure bounds and unbounded power-law growth -/

/-- Quadratic floor for two-class alternating Lehmer families: at `d = 2`,
`M(P) ≥ max(2, twoClassOddDelta m a - 1)`. -/
theorem quadratic_two_class_mahlerMeasure_ge {m : ℕ} {a b : ℤ} {P : ℤ[X]}
    (hm : 1 ≤ m) (hP : InAlternatingResidueClass (m : ℤ) a b P) (hdeg2 : P.natDegree = 1 + 1) :
    max (2 : ℝ) ((twoClassOddDelta m a : ℝ) - 1) ≤ intMahlerMeasure P := by
  obtain ⟨habs3, hquad⟩ := quadratic_lehmerCandidate_mahlerMeasure_ge hP.1 hdeg2
  rcases hP.2.1 1 le_rfl (by omega) odd_one with ⟨t, ht⟩
  have hdelta_le : (twoClassOddDelta m a : ℤ) ≤ |P.coeff 1| := by
    have hcast : (twoClassOddDelta m a : ℤ) = |centeredResidue m a| :=
      Int.natCast_natAbs (centeredResidue m a)
    rw [hcast]
    have heq : P.coeff 1 = a + t * (m : ℤ) := by linarith
    rw [heq]
    exact abs_centeredResidue_le_shift hm a t
  have habs3R : (3 : ℝ) ≤ |(P.coeff 1 : ℝ)| := by exact_mod_cast habs3
  have habsDR : (twoClassOddDelta m a : ℝ) ≤ |(P.coeff 1 : ℝ)| := by
    have hZ : ((twoClassOddDelta m a : ℤ) : ℝ) ≤ ((|P.coeff 1| : ℤ) : ℝ) := by
      exact_mod_cast hdelta_le
    simpa using hZ
  exact max_le (by linarith) (by linarith)

/-- **Degree-`≥ 4` Two-Class Pigeonhole Power Inequality (`m ≥ 2`, `K < twoClassMaxDelta m a b`)**:
For every modulus `m ≥ 2`, residues `a, b ∈ ℤ` with
`twoClassPigeonholeStep m < twoClassMaxDelta m a b`, and even-degree `P ∈ 𝒫_{m, a, b}` with
`4 ≤ P.natDegree`,
`((m : ℝ) / (6 * (twoClassPigeonholeStep m : ℝ))) ^ P.natDegree ≤ M(P) ^ (P.natDegree + 2)`. -/
theorem pigeonhole_two_class_deg4_pow_bound {m : ℕ} {a b : ℤ} {P : ℤ[X]}
    (hm : 2 ≤ m) (hdelta : twoClassPigeonholeStep m < twoClassMaxDelta m a b)
    (hP : InAlternatingResidueClass (m : ℤ) a b P) (hd4 : 4 ≤ P.natDegree) :
    ((m : ℝ) / (6 * (twoClassPigeonholeStep m : ℝ))) ^ P.natDegree ≤
      (intMahlerMeasure P) ^ (P.natDegree + 2) := by
  set K : ℕ := twoClassPigeonholeStep m
  set d : ℕ := P.natDegree
  obtain ⟨u, v, w, hu1, huK, hvK, hwK, hua_dvd, hue_dvd⟩ :=
    simultaneous_3d_pigeonhole_congruence hm a (b - 1)
  set T : ℤ[X] := (C u + C v * X + C w * X ^ 2) - X ^ d * (C w + C v * X + C u * X ^ 2)
  have hres_ne : P.resultant T d (d + 2) ≠ 0 := by
    intro hres0
    obtain ⟨hv_eq, hw_eq⟩ := two_class_pigeonhole_lift_eq_of_resultant_zero hP.1 hd4 hu1 hres0
    have hc1_le : |P.coeff 1| ≤ (K : ℤ) := by
      have hmul : |u * P.coeff 1| ≤ (K : ℤ) := hv_eq ▸ hvK
      rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ u)] at hmul
      exact (le_mul_of_one_le_left (abs_nonneg _) hu1).trans hmul
    have hc2_le : |P.coeff 2 - 1| ≤ (K : ℤ) := by
      have hmul : |u * (P.coeff 2 - 1)| ≤ (K : ℤ) := hw_eq ▸ hwK
      rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ u)] at hmul
      exact (le_mul_of_one_le_left (abs_nonneg _) hu1).trans hmul
    rcases hP.2.1 1 le_rfl (by omega) odd_one with ⟨t₁, ht₁⟩
    rcases hP.2.2 2 (by omega) (by omega) even_two with ⟨t₂, ht₂⟩
    have hδa_le : twoClassOddDelta m a ≤ K := by
      have hZ : (twoClassOddDelta m a : ℤ) ≤ (K : ℤ) := by
        have hcast : (twoClassOddDelta m a : ℤ) = |centeredResidue m a| :=
          Int.natCast_natAbs (centeredResidue m a)
        rw [hcast]
        have heq : P.coeff 1 = a + t₁ * (m : ℤ) := by linarith
        exact (heq ▸ abs_centeredResidue_le_shift (by omega : 1 ≤ m) a t₁).trans hc1_le
      exact_mod_cast hZ
    have hδb_le : singleClassDelta m b ≤ K := by
      have hZ : (singleClassDelta m b : ℤ) ≤ (K : ℤ) := by
        have hmin := (exists_shift_eq_singleClassDelta (by omega : 1 ≤ m) b).1 t₂
        have heq : P.coeff 2 - 1 = b - 1 + t₂ * (m : ℤ) := by linarith
        exact (heq ▸ hmin).trans hc2_le
      exact_mod_cast hZ
    have hmax_le : twoClassMaxDelta m a b ≤ K := max_le hδa_le hδb_le
    exact Nat.not_le_of_gt hdelta hmax_le
  obtain ⟨Q₀, hQ₀⟩ := alternating_residue_class_mod_decomp hP hP.1.evenDeg
    (by simp : (m : ℤ) ∣ (a - a)) (by simp : (m : ℤ) ∣ (b - 1 - (b - 1)))
  rcases hua_dvd with ⟨q₁, hq₁⟩
  rcases hue_dvd with ⟨q₂, hq₂⟩
  have hT_mod : ∃ QT : ℤ[X], T = C (m : ℤ) * QT + P * (C u * (1 - X ^ 2)) := by
    refine ⟨C u * Q₀ - (C q₁ * (X - X ^ (d + 1)) + C q₂ * (X ^ 2 - X ^ d)), ?_⟩
    have hCv : C v = C u * C a - C (m : ℤ) * C q₁ := by
      have : v = u * a - (m : ℤ) * q₁ := by linarith
      rw [this, map_sub, map_mul, map_mul]
    have hCw : C w = C u * C (b - 1) - C (m : ℤ) * C q₂ := by
      have : w = u * (b - 1) - (m : ℤ) * q₂ := by linarith
      rw [this, map_sub, map_mul, map_mul]
    have hd1 : X ^ (d + 1) = (X ^ d : ℤ[X]) * X := by rw [pow_succ]
    calc
      T = C u * ((1 + C a * X + C (b - 1) * X ^ 2) -
            X ^ d * (C (b - 1) + C a * X + X ^ 2)) -
            C (m : ℤ) * (C q₁ * (X - X ^ (d + 1)) + C q₂ * (X ^ 2 - X ^ d)) := by
          dsimp [T]; rw [hCv, hCw, hd1]; ring
      _ = C u * (C (m : ℤ) * Q₀ + P * (1 - X ^ 2)) -
            C (m : ℤ) * (C q₁ * (X - X ^ (d + 1)) + C q₂ * (X ^ 2 - X ^ d)) := by rw [hQ₀]
      _ = C (m : ℤ) * (C u * Q₀ - (C q₁ * (X - X ^ (d + 1)) + C q₂ * (X ^ 2 - X ^ d))) +
            P * (C u * (1 - X ^ 2)) := by ring
  rcases hT_mod with ⟨QT, hQT⟩
  have hTdeg : T.natDegree ≤ d + 2 := (two_class_lift_deg_and_coeffs u v w hd4).1
  have hu1mX2 : (C u * (1 - X ^ 2) : ℤ[X]).natDegree + P.natDegree ≤ d + 2 := by
    have hle2 : (C u * (1 - X ^ 2) : ℤ[X]).natDegree ≤ 2 :=
      (natDegree_C_mul_le _ _).trans (by simpa using cyclotomic_binomial_sub_natDegree_le 1 2)
    omega
  have hres_ge := pow_le_abs_resultant_of_dvd (by omega : (0 : ℤ) < (m : ℤ))
    (pow_dvd_resultant_of_mod_mul P T (C u * (1 - X ^ 2)) QT (m : ℤ) (d + 2) hu1mX2 hQT)
    hres_ne
  have hK_pos : (0 : ℝ) < 6 * (K : ℝ) := by
    have hK_cube : 0 < K := by
      by_contra h0
      have hK0 : K = 0 := by omega
      have hspec := twoClassPigeonholeStep_spec m
      change m * m < (K + 1) ^ 3 at hspec
      rw [hK0] at hspec; nlinarith
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_cube
    linarith
  have hu_abs : |(u : ℝ)| = (u : ℝ) :=
    abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ u))
  have hT_sup : ∀ z : ℂ, ‖z‖ = 1 → ‖(T.map (Int.castRingHom ℂ)).eval z‖ ≤ 6 * (K : ℝ) := by
    intro z hz
    have hz2 : ‖z ^ 2‖ = 1 := by rw [norm_pow, hz, one_pow]
    have hzd : ‖z ^ d‖ = 1 := by rw [norm_pow, hz, one_pow]
    have hev : (T.map (Int.castRingHom ℂ)).eval z =
        ((u : ℂ) + (v : ℂ) * z + (w : ℂ) * z ^ 2) -
          z ^ d * ((w : ℂ) + (v : ℂ) * z + (u : ℂ) * z ^ 2) := by
      dsimp [T]; simp
    rw [hev]
    have h1 : ‖(u : ℂ) + (v : ℂ) * z + (w : ℂ) * z ^ 2‖ ≤ (u : ℝ) + |(v : ℝ)| + |(w : ℝ)| := by
      calc
        ‖(u : ℂ) + (v : ℂ) * z + (w : ℂ) * z ^ 2‖
            ≤ ‖(u : ℂ) + (v : ℂ) * z‖ + ‖(w : ℂ) * z ^ 2‖ := norm_add_le _ _
        _ ≤ ‖(u : ℂ)‖ + ‖(v : ℂ) * z‖ + ‖(w : ℂ) * z ^ 2‖ := by
              linarith [norm_add_le (u : ℂ) ((v : ℂ) * z)]
        _ = (u : ℝ) + |(v : ℝ)| + |(w : ℝ)| := by
              rw [norm_mul, hz, mul_one, norm_mul, hz2, mul_one,
                Complex.norm_intCast, Complex.norm_intCast, Complex.norm_intCast, hu_abs]
    have h2 : ‖z ^ d * ((w : ℂ) + (v : ℂ) * z + (u : ℂ) * z ^ 2)‖ ≤
        |(w : ℝ)| + |(v : ℝ)| + (u : ℝ) := by
      rw [norm_mul, hzd, one_mul]
      calc
        ‖(w : ℂ) + (v : ℂ) * z + (u : ℂ) * z ^ 2‖
            ≤ ‖(w : ℂ) + (v : ℂ) * z‖ + ‖(u : ℂ) * z ^ 2‖ := norm_add_le _ _
        _ ≤ ‖(w : ℂ)‖ + ‖(v : ℂ) * z‖ + ‖(u : ℂ) * z ^ 2‖ := by
              linarith [norm_add_le (w : ℂ) ((v : ℂ) * z)]
        _ = |(w : ℝ)| + |(v : ℝ)| + (u : ℝ) := by
              rw [norm_mul, hz, mul_one, norm_mul, hz2, mul_one,
                Complex.norm_intCast, Complex.norm_intCast, Complex.norm_intCast, hu_abs]
    have huKR : (u : ℝ) ≤ (K : ℝ) := by exact_mod_cast huK
    have hvKR : |(v : ℝ)| ≤ (K : ℝ) := by
      have : ((|v| : ℤ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hvK
      simpa using this
    have hwKR : |(w : ℝ)| ≤ (K : ℝ) := by
      have : ((|w| : ℤ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hwK
      simpa using this
    linarith [norm_sub_le ((u : ℂ) + (v : ℂ) * z + (w : ℂ) * z ^ 2)
      (z ^ d * ((w : ℂ) + (v : ℂ) * z + (u : ℂ) * z ^ 2))]
  have hres_le := abs_resultant_le_sup_pow_mul_intMahlerMeasure_pow P T (d + 2)
    hP.1.monic hTdeg hK_pos.le hT_sup
  rw [div_pow, div_le_iff₀ (pow_pos hK_pos d), mul_comm ((intMahlerMeasure P) ^ (d + 2))]
  exact hres_ge.trans hres_le

/-- **Theorem 4A — General Bilu-Free Two-Class Mahler Measure Lower Bound (`m ≥ 217`,
`twoClassPigeonholeStep m < twoClassMaxDelta m a b`)**:
Whenever `m ≥ 217` and `twoClassPigeonholeStep m < twoClassMaxDelta m a b`, the explicit constant
`c := min (max 2 (twoClassOddDelta m a - 1)) ((m / (6 * twoClassPigeonholeStep m))^(2 / 3))`
satisfies `1 < c` and `c ≤ intMahlerMeasure P` for every `P ∈ 𝒫_{m, a, b}`. -/
theorem pigeonhole_two_class_general_mahler_bound {m : ℕ} {a b : ℤ}
    (hm : 217 ≤ m) (hdelta : twoClassPigeonholeStep m < twoClassMaxDelta m a b) :
    let c := min (max (2 : ℝ) ((twoClassOddDelta m a : ℝ) - 1))
      (((m : ℝ) / (6 * (twoClassPigeonholeStep m : ℝ))) ^ ((2 : ℝ) / 3))
    1 < c ∧ (∀ P : ℤ[X], InAlternatingResidueClass (m : ℤ) a b P → c ≤ intMahlerMeasure P) := by
  intro c
  set K : ℕ := twoClassPigeonholeStep m
  have h6K_lt : 6 * K < m := six_mul_twoClassPigeonholeStep_lt hm
  have hK36 : 36 ≤ K := thirtySix_le_twoClassPigeonholeStep hm
  have hden_pos : (0 : ℝ) < 6 * (K : ℝ) := by
    have : (36 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK36
    linarith
  have hbase_gt1 : 1 < (m : ℝ) / (6 * (K : ℝ)) := by
    rw [one_lt_div hden_pos]
    have : ((6 * K : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast h6K_lt
    push_cast at this; exact this
  have hc_gt1 : 1 < c := by
    dsimp [c]
    refine lt_min ((by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)) ?_
    exact Real.one_lt_rpow hbase_gt1 (by norm_num)
  refine ⟨hc_gt1, fun P hP ↦ ?_⟩
  rcases eq_or_lt_of_le hP.1.twoLeDeg with hdeg2 | hdeg_gt2
  · exact (min_le_left _ _).trans
      (quadratic_two_class_mahlerMeasure_ge (by omega : 1 ≤ m) hP hdeg2.symm)
  · have hd4 : 4 ≤ P.natDegree := by rcases hP.1.evenDeg with ⟨t, ht⟩; omega
    have hpow := pigeonhole_two_class_deg4_pow_bound (by omega : 2 ≤ m) hdelta hP hd4
    have hrpow_d := rpow_le_of_pow_le_pow hbase_gt1.le hP.1.intMahlerMeasure_pos (by omega) hpow
    have hexp : (2 : ℝ) / 3 ≤ (P.natDegree : ℝ) / ((P.natDegree + 2 : ℕ) : ℝ) := by
      have hd4R : (4 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hd4
      rw [Nat.cast_add, Nat.cast_ofNat, div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have hM := (Real.rpow_le_rpow_of_exponent_le hbase_gt1.le hexp).trans hrpow_d
    exact (min_le_right _ _).trans hM

/-- **Theorem 4B — Cap-Free Unbounded Two-Class Power Law (`m ≥ 217`,
`twoClassPigeonholeStep m < twoClassOddDelta m a`)**:
Whenever `m ≥ 217` and `twoClassPigeonholeStep m < twoClassOddDelta m a` (holding for a proportion
`1 - O(m^(-1/3)) → 1` of all residue pairs `(a, b) mod m`), EVERY `P ∈ 𝒫_{m, a, b}` (of ANY even
degree `d ≥ 2`, with no quadratic cap) satisfies
`((m : ℝ) / (6 * (twoClassPigeonholeStep m : ℝ))) ^ (2 / 3) ≤ intMahlerMeasure P` and
`(((m : ℝ) ^ (1 / 3)) / 6) ^ (2 / 3) ≤ intMahlerMeasure P`. -/
theorem pigeonhole_two_class_unbounded_power_law {m : ℕ} {a b : ℤ} {P : ℤ[X]}
    (hm : 217 ≤ m) (hdelta_odd : twoClassPigeonholeStep m < twoClassOddDelta m a)
    (hP : InAlternatingResidueClass (m : ℤ) a b P) :
    ((m : ℝ) / (6 * (twoClassPigeonholeStep m : ℝ))) ^ ((2 : ℝ) / 3) ≤ intMahlerMeasure P ∧
      (((m : ℝ) ^ ((1 : ℝ) / 3)) / 6) ^ ((2 : ℝ) / 3) ≤ intMahlerMeasure P := by
  set K : ℕ := twoClassPigeonholeStep m
  have hdelta_max : K < twoClassMaxDelta m a b :=
    lt_of_lt_of_le hdelta_odd (le_max_left _ _)
  have hK36 : 36 ≤ K := thirtySix_le_twoClassPigeonholeStep hm
  have hKR : (36 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK36
  have h6K_lt : 6 * K < m := six_mul_twoClassPigeonholeStep_lt hm
  have hbase_gt1 : 1 < (m : ℝ) / (6 * (K : ℝ)) := by
    rw [one_lt_div (by linarith)]
    have : ((6 * K : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast h6K_lt
    push_cast at this; exact this
  have hgen := (pigeonhole_two_class_general_mahler_bound hm hdelta_max).2 P hP
  -- Show (m / (6 K))^(2/3) ≤ K ≤ δ_a - 1 ≤ max 2 (δ_a - 1)!
  have hbase_le_K : (m : ℝ) / (6 * (K : ℝ)) ≤ (K : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    have hspec := twoClassPigeonholeStep_spec m
    have hspecR : ((m * m : ℕ) : ℝ) < (((K + 1) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hspec
    push_cast at hspecR
    have hsq_le : (m : ℝ) ^ 2 ≤ (6 * (K : ℝ) ^ 2) ^ 2 := by nlinarith
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have h6K2_nn : (0 : ℝ) ≤ 6 * (K : ℝ) ^ 2 := by positivity
    nlinarith [sq_nonneg ((m : ℝ) - 6 * (K : ℝ) ^ 2)]
  have hK_le_max : (K : ℝ) ≤ max (2 : ℝ) ((twoClassOddDelta m a : ℝ) - 1) := by
    have hK1 : K + 1 ≤ twoClassOddDelta m a := hdelta_odd
    have hK1R : ((K + 1 : ℕ) : ℝ) ≤ (twoClassOddDelta m a : ℝ) := by exact_mod_cast hK1
    push_cast at hK1R
    exact (by linarith : (K : ℝ) ≤ (twoClassOddDelta m a : ℝ) - 1).trans (le_max_right _ _)
  have hrpow_le_max :
      ((m : ℝ) / (6 * (K : ℝ))) ^ ((2 : ℝ) / 3) ≤
        max (2 : ℝ) ((twoClassOddDelta m a : ℝ) - 1) :=
    (Real.rpow_le_self_of_one_le hbase_gt1.le (by norm_num)).trans (hbase_le_K.trans hK_le_max)
  have hmain : ((m : ℝ) / (6 * (K : ℝ))) ^ ((2 : ℝ) / 3) ≤ intMahlerMeasure P := by
    have hmin_eq :
        ((m : ℝ) / (6 * (K : ℝ))) ^ ((2 : ℝ) / 3) ≤
          min (max (2 : ℝ) ((twoClassOddDelta m a : ℝ) - 1))
            (((m : ℝ) / (6 * (K : ℝ))) ^ ((2 : ℝ) / 3)) :=
      le_min hrpow_le_max le_rfl
    exact hmin_eq.trans hgen
  refine ⟨hmain, ?_⟩
  have hK_le_m23 : (K : ℝ) ≤ (m : ℝ) ^ ((2 : ℝ) / 3) := by
    have hcube := cube_twoClassPigeonholeStep_le (m := m) (by omega)
    have hcubeR : ((K ^ 3 : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) := by exact_mod_cast hcube
    push_cast at hcubeR
    have hp3 : (K : ℝ) ^ 3 ≤ ((m : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 := by
      rw [← Real.rpow_natCast ((m : ℝ) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul (by positivity)]
      have h2 : (2 : ℝ) / 3 * (3 : ℕ) = (2 : ℕ) := by norm_num
      rw [h2, Real.rpow_natCast]
      nlinarith
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hp3
  have hm13_le : ((m : ℝ) ^ ((1 : ℝ) / 3)) / 6 ≤ (m : ℝ) / (6 * (K : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    have hm_split : ((m : ℝ) ^ ((1 : ℝ) / 3)) * ((m : ℝ) ^ ((2 : ℝ) / 3)) = (m : ℝ) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < (m : ℝ))]
      norm_num
    have hmul := mul_le_mul_of_nonneg_left hK_le_m23
      (show 0 ≤ 6 * ((m : ℝ) ^ ((1 : ℝ) / 3)) by positivity)
    linarith
  exact (Real.rpow_le_rpow (by positivity) hm13_le (by positivity)).trans hmain

end TruthMines.LehmerMahlerThueAndBiluFreeBounds
