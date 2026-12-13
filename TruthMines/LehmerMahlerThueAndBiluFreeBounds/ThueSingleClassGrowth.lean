import TruthMines.LehmerMahlerCongruenceBounds.MissingModulus6AndOddPairedBounds

/-!
# Thue 2D Pigeonhole Lifts and Unbounded `δ`-Growth for Single-Class Lehmer Families

In *On Lehmer's Problem* (`arXiv:2610.33631v1`, October 2026, Theorem 1.1 and Corollary 1.1),
Piyush Kumar Jha and R. Thangadurai establish a Mahler measure gap `M(P) ≥ c_{r, m} > 1` for
monic irreducible reciprocal non-cyclotomic integer polynomials `P ∈ 𝒫_{m, r}` via the
D'Andrea–Narváez-Clauss–Sombra effective Bilu equidistribution theorem and Voutier's height bound.
Set `δ(m, r) := min_{t ∈ ℤ} |r - 1 + t m|`. For all residue classes with `δ(m, r) ≥ 3` and
`2 δ(m, r) < m`, Jha–Thangadurai's constant
`c_{r, m} = exp(min{log(3/2), log((3+√5)/2), V(D₀), Δ/40, 9 Δ² / (128 K_δ²)})`
is **globally capped at `3 / 2`** regardless of how large `δ(m, r)` and `m` become.

This module breaks the `3 / 2` ceiling and eliminates all equidistribution and Lehmer-height
machinery in the growing-`δ` regime via a 2D Thue pigeonhole congruence lift:

1. **`thue_pigeonhole_congruence`**: For every modulus `m ≥ 2` and integer `c`, setting
   `K := Nat.sqrt m`, there exist integers `1 ≤ u ≤ K` and `|v| ≤ K` with `m ∣ (u c - v)`.
2. **`comparison_poly_mahlerMeasure_ge`**: Whenever an even-degree `IsLehmerCandidate P` (`d ≥ 4`)
   satisfies `(1 + c₀ X) - X^d (c₀ + X) = P * (1 - X)` with `|c₀| ≥ 3`, real-root sign changes on
   `[-(c₀ + 1), -c₀]` (for `c₀ ≥ 3`) and `[|c₀| - 1, |c₀|]` (for `c₀ ≤ -3`) yield
   `intMahlerMeasure P ≥ |c₀| - 1` (sharpening Jha–Thangadurai Lemma 3.3's constant `3 / 2` to
   linear growth in `|c₀|`).
3. **`thue_single_class_high_delta_mahler_bound` & `thue_single_class_unbounded_delta_growth`**:
   * Whenever `m ≥ 17` and `Nat.sqrt m < singleClassDelta m r`, the Thue lift
     `T_{d, u, v}(X) = (u + v X) - X^d (v + u X)` has nonvanishing resultant with every
     `P ∈ 𝒫_{m, r}` of degree `d ≥ 4`, and the `d = 2` floor `δ - 2` strictly exceeds
     `(m / (4 * Nat.sqrt m))^(4 / 5)`, yielding the **cap-free** power law
     `M(P) ≥ (m / (4 * Nat.sqrt m))^(4 / 5) ≥ (√m / 4)^(4 / 5)` across **all** even degrees `d ≥ 2`.
   * Across **all** `m ≥ 17` and `singleClassDelta m r ≥ 3`,
     `M(P) ≥ min(max(2, δ - 2), (m / (4 * Nat.sqrt m))^(4 / 5)) ≥ min(max(2, δ - 2), (√(2δ) / 4)^(4 / 5))`.
     (In the second, modulus-independent envelope, `(√(2δ) / 4)^(4 / 5) ≤ 1` for `3 ≤ δ ≤ 8` where
     `M(P) > 1` is already trivial, and strictly exceeds `1` for `δ ≥ 9`, growing as
     `Ω(δ^(2 / 5)) → +∞` as `δ(m, r) → +∞`.)

On the upper-bound side, Jha and Thangadurai (`Theorem 1.4`) already construct monic irreducible
reciprocal non-cyclotomic integer polynomials in every even degree `d ≥ 2` satisfying
`A - 1 < M(P) < A` (giving `δ < M(P) < δ + 1` in `𝒫_{m, δ + 1}` at `A = δ + 1`, `m ≥ 2δ`, and
`δ - 2 < M(X^2 - (δ - 1) X + 1) < δ - 1` in `𝒫_{m, m + 1 - δ}` at `d = 2, A = δ - 1` under
`X ↦ -X` for `δ ≥ 5`), showing that `inf_{P ∈ 𝒫_{m, r}} M(P) = O(δ)` cannot grow with `m` alone
when `δ(m, r)` is fixed.
-/

set_option autoImplicit false

open scoped Polynomial
open Polynomial
open TruthMines.LehmerMahlerCongruenceBounds

namespace TruthMines.LehmerMahlerThueAndBiluFreeBounds

/-! ## Centered residue distance `δ(m, r) = min_{t ∈ ℤ} |r - 1 + t m|` -/

/-- Centered representative of `x : ℤ` modulo `m : ℕ` in `(-m/2, m/2]`. -/
def centeredResidue (m : ℕ) (x : ℤ) : ℤ :=
  let rem := x % (m : ℤ)
  if 2 * rem ≤ (m : ℤ) then rem else rem - (m : ℤ)

/-- Centered shift `c ≡ r - 1 (mod m)` satisfying `2 |c| ≤ m`. -/
def singleClassCenteredShift (m : ℕ) (r : ℤ) : ℤ :=
  centeredResidue m (r - 1)

/-- Distance `δ(m, r) = min_{t ∈ ℤ} |r - 1 + t m|` from `r` to `1` modulo `m`. -/
def singleClassDelta (m : ℕ) (r : ℤ) : ℕ :=
  (singleClassCenteredShift m r).natAbs

lemma dvd_sub_centeredResidue {m : ℕ} (x : ℤ) :
    (m : ℤ) ∣ (x - centeredResidue m x) := by
  dsimp [centeredResidue]
  have hdiv : (m : ℤ) ∣ (x - x % (m : ℤ)) := by
    refine ⟨x / (m : ℤ), ?_⟩
    rw [Int.emod_def]
    ring
  split_ifs
  · exact hdiv
  · have hsub : x - (x % (m : ℤ) - (m : ℤ)) = (x - x % (m : ℤ)) + (m : ℤ) := by ring
    rw [hsub]
    exact dvd_add hdiv (dvd_refl (m : ℤ))

lemma two_mul_abs_centeredResidue_le {m : ℕ} (hm : 1 ≤ m) (x : ℤ) :
    2 * |centeredResidue m x| ≤ (m : ℤ) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hnn : 0 ≤ x % (m : ℤ) := Int.emod_nonneg x hmZ.ne'
  have hlt : x % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos x hmZ
  dsimp [centeredResidue]
  split_ifs with hle
  · rw [abs_of_nonneg hnn]
    exact hle
  · rw [abs_of_neg (by omega)]
    omega

lemma abs_centeredResidue_le_shift {m : ℕ} (hm : 1 ≤ m) (x t : ℤ) :
    |centeredResidue m x| ≤ |x + t * (m : ℤ)| := by
  set c := centeredResidue m x
  have h2c : 2 * |c| ≤ (m : ℤ) := two_mul_abs_centeredResidue_le hm x
  rcases dvd_sub_centeredResidue (m := m) x with ⟨q, hq⟩
  have hx : x + t * (m : ℤ) = c + (q + t) * (m : ℤ) := by linarith
  rw [hx]
  rcases eq_or_ne (q + t) 0 with hqt0 | hqt_ne
  · simp [hqt0]
  · have h1 : (1 : ℤ) ≤ |q + t| := Int.one_le_abs hqt_ne
    have hm_nonneg : (0 : ℤ) ≤ (m : ℤ) := by omega
    have hmul_ge : (m : ℤ) ≤ |(q + t) * (m : ℤ)| := by
      rw [abs_mul, abs_of_nonneg hm_nonneg]
      exact le_mul_of_one_le_left hm_nonneg h1
    have htri : |(q + t) * (m : ℤ)| ≤ |c + (q + t) * (m : ℤ)| + |(-c)| := by
      have hid : (q + t) * (m : ℤ) = (c + (q + t) * (m : ℤ)) + (-c) := by ring
      simpa [← hid] using abs_add_le (c + (q + t) * (m : ℤ)) (-c)
    rw [abs_neg] at htri
    omega

lemma exists_shift_eq_singleClassDelta {m : ℕ} (hm : 1 ≤ m) (r : ℤ) :
    (∀ t : ℤ, (singleClassDelta m r : ℤ) ≤ |r - 1 + t * (m : ℤ)|) ∧
      (∃ t : ℤ, |r - 1 + t * (m : ℤ)| = (singleClassDelta m r : ℤ)) ∧
      2 * singleClassDelta m r ≤ m ∧
      (m : ℤ) ∣ (r - 1 - singleClassCenteredShift m r) := by
  have hcast : (singleClassDelta m r : ℤ) = |singleClassCenteredShift m r| :=
    Int.natCast_natAbs (singleClassCenteredShift m r)
  refine ⟨?_, ?_, ?_, dvd_sub_centeredResidue (r - 1)⟩
  · intro t
    rw [hcast]
    exact abs_centeredResidue_le_shift hm (r - 1) t
  · rcases dvd_sub_centeredResidue (m := m) (r - 1) with ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    have heq : r - 1 + (-q) * (m : ℤ) = singleClassCenteredShift m r := by
      dsimp [singleClassCenteredShift]
      linarith
    rw [heq, hcast]
  · have h2 := two_mul_abs_centeredResidue_le hm (r - 1)
    change 2 * |singleClassCenteredShift m r| ≤ (m : ℤ) at h2
    rw [← hcast] at h2
    exact_mod_cast h2

/-! ## Elementary `Nat.sqrt` helpers and Thue's 2D Pigeonhole Congruence Lemma -/

lemma le_nat_sqrt_of_sq_le {k m : ℕ} (h : k * k ≤ m) : k ≤ Nat.sqrt m := by
  by_contra hnot
  have hge : Nat.sqrt m + 1 ≤ k := by omega
  have hlt : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := Nat.lt_succ_sqrt m
  have hmul : (Nat.sqrt m + 1) * (Nat.sqrt m + 1) ≤ k * k := Nat.mul_le_mul hge hge
  omega

lemma nat_sqrt_le_of_lt_succ_sq {k m : ℕ} (h : m < (k + 1) * (k + 1)) : Nat.sqrt m ≤ k := by
  by_contra hnot
  have hge : k + 1 ≤ Nat.sqrt m := by omega
  have hsq : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
  have hmul : (k + 1) * (k + 1) ≤ Nat.sqrt m * Nat.sqrt m := Nat.mul_le_mul hge hge
  omega

/-- **Thue's 2D Pigeonhole Congruence Lemma**: for every integer modulus `m ≥ 2` and `c ∈ ℤ`,
there exist `1 ≤ u ≤ Nat.sqrt m` and `|v| ≤ Nat.sqrt m` such that `m ∣ (u * c - v)`. -/
theorem thue_pigeonhole_congruence {m : ℕ} (hm : 2 ≤ m) (c : ℤ) :
    ∃ u v : ℤ, 1 ≤ u ∧ u ≤ (Nat.sqrt m : ℤ) ∧ |v| ≤ (Nat.sqrt m : ℤ) ∧
      (m : ℤ) ∣ (u * c - v) := by
  set K : ℕ := Nat.sqrt m
  have hK_lt_m : K < m := by
    by_contra hge
    have hm_le : m ≤ K := Nat.le_of_not_lt hge
    have hsq : K * K ≤ m := Nat.sqrt_le m
    have hm2 : m * m ≤ K * K := Nat.mul_le_mul hm_le hm_le
    nlinarith
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  let val : Fin (K + 1) × Fin (K + 1) → ℤ :=
    fun p ↦ ((p.1 : ℕ) : ℤ) * c - ((p.2 : ℕ) : ℤ)
  let f : Fin (K + 1) × Fin (K + 1) → Fin m :=
    fun p ↦ ⟨(val p % (m : ℤ)).toNat, by
      have hnn : 0 ≤ val p % (m : ℤ) := Int.emod_nonneg _ hmZ.ne'
      have hlt : val p % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ hmZ
      omega⟩
  have hcard : Fintype.card (Fin m) < Fintype.card (Fin (K + 1) × Fin (K + 1)) := by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt m
  obtain ⟨p, q, hpq_ne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hdvd : (m : ℤ) ∣
      ((((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ)) * c - (((p.2 : ℕ) : ℤ) - ((q.2 : ℕ) : ℤ))) := by
    have htoNat : (val p % (m : ℤ)).toNat = (val q % (m : ℤ)).toNat :=
      congrArg Fin.val hfeq
    have hnn_p : 0 ≤ val p % (m : ℤ) := Int.emod_nonneg _ hmZ.ne'
    have hnn_q : 0 ≤ val q % (m : ℤ) := Int.emod_nonneg _ hmZ.ne'
    have hmod_eq : val p % (m : ℤ) = val q % (m : ℤ) := by omega
    refine ⟨val p / (m : ℤ) - val q / (m : ℤ), ?_⟩
    have hp_div : val p % (m : ℤ) = val p - (m : ℤ) * (val p / (m : ℤ)) := Int.emod_def _ _
    have hq_div : val q % (m : ℤ) = val q - (m : ℤ) * (val q / (m : ℤ)) := Int.emod_def _ _
    have hval_diff : (((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ)) * c -
        (((p.2 : ℕ) : ℤ) - ((q.2 : ℕ) : ℤ)) = val p - val q := by
      dsimp [val]; ring
    rw [hval_diff]
    linarith
  have hp2_le : (p.2 : ℕ) ≤ K := Nat.le_of_lt_succ p.2.isLt
  have hq2_le : (q.2 : ℕ) ≤ K := Nat.le_of_lt_succ q.2.isLt
  have hp1_ne : (p.1 : ℕ) ≠ (q.1 : ℕ) := by
    intro heq1
    have hsub1 : ((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ) = 0 := by omega
    rw [hsub1, zero_mul, zero_sub, dvd_neg] at hdvd
    have heq2 : (p.2 : ℕ) = (q.2 : ℕ) := by
      by_contra hne2
      rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
      · have hpos : (0 : ℤ) < ((q.2 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ) := by omega
        have hdvd' : (m : ℤ) ∣ (((q.2 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ)) := by
          simpa using dvd_neg.mpr hdvd
        have hle := Int.le_of_dvd hpos hdvd'
        omega
      · have hpos : (0 : ℤ) < ((p.2 : ℕ) : ℤ) - ((q.2 : ℕ) : ℤ) := by omega
        have hle := Int.le_of_dvd hpos hdvd
        omega
    exact hpq_ne (Prod.ext (Fin.ext heq1) (Fin.ext heq2))
  have hp1_le : (p.1 : ℕ) ≤ K := Nat.le_of_lt_succ p.1.isLt
  have hq1_le : (q.1 : ℕ) ≤ K := Nat.le_of_lt_succ q.1.isLt
  rcases lt_or_gt_of_ne hp1_ne with hlt | hgt
  · refine ⟨((q.1 : ℕ) : ℤ) - ((p.1 : ℕ) : ℤ), ((q.2 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ),
      by omega, by omega, ?_, ?_⟩
    · rw [abs_le]; constructor <;> omega
    · have hneg := dvd_neg.mpr hdvd
      convert hneg using 1
      ring
  · refine ⟨((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ) - ((q.2 : ℕ) : ℤ),
      by omega, by omega, ?_, hdvd⟩
    rw [abs_le]; constructor <;> omega

lemma four_mul_sqrt_lt_of_seventeen_le {m : ℕ} (hm : 17 ≤ m) :
    4 * Nat.sqrt m < m := by
  by_cases h25 : m < 25
  · have hle4 : Nat.sqrt m ≤ 4 := nat_sqrt_le_of_lt_succ_sq (by omega : m < (4 + 1) * (4 + 1))
    omega
  · have h5 : 5 ≤ Nat.sqrt m := le_nat_sqrt_of_sq_le (by omega : 5 * 5 ≤ m)
    have hsq : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
    nlinarith

/-! ## Sharpened comparison-polynomial Mahler measure bound `M(P) ≥ |c₀| - 1` -/

/-- **Sharpened Comparison-Polynomial Real-Root Lower Bound**:
If `P` is an even-degree `IsLehmerCandidate` with `4 ≤ P.natDegree` and
`(1 + c₀ X) - X^d (c₀ + X) = P * (1 - X)` for an integer `c₀` with `3 ≤ |c₀|`, then
`|c₀| - 1 ≤ intMahlerMeasure P` (sharpening Jha–Thangadurai Lemma 3.3's constant bound `3 / 2` to
linear growth in `|c₀|`). -/
theorem comparison_poly_mahlerMeasure_ge {P : ℤ[X]} {c₀ : ℤ}
    (hP : IsLehmerCandidate P) (hd4 : 4 ≤ P.natDegree) (hc₀ : 3 ≤ |c₀|)
    (hfac : (1 + C c₀ * X) - X ^ P.natDegree * (C c₀ + X) = P * (1 - X)) :
    |(c₀ : ℝ)| - 1 ≤ intMahlerMeasure P := by
  set d : ℕ := P.natDegree
  have hreal : ∀ x : ℝ,
      (1 + (c₀ : ℝ) * x) - x ^ d * ((c₀ : ℝ) + x) =
        (P.map (Int.castRingHom ℝ)).eval x * (1 - x) := by
    intro x
    have hmap := congrArg (fun F : ℤ[X] ↦ (F.map (Int.castRingHom ℝ)).eval x) hfac
    have hCc : (C c₀ : ℤ[X]).map (Int.castRingHom ℝ) = C (c₀ : ℝ) := by simp
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
      Polynomial.map_pow, Polynomial.map_X, hCc, eval_sub, eval_add, eval_mul, eval_one,
      eval_pow, eval_X, eval_C] at hmap
    exact hmap
  rcases le_or_gt 0 c₀ with hpos | hneg
  · have hc3 : 3 ≤ c₀ := by rwa [abs_of_nonneg hpos] at hc₀
    have hcR : (3 : ℝ) ≤ (c₀ : ℝ) := by exact_mod_cast hc3
    have hev_hi : (P.map (Int.castRingHom ℝ)).eval (-(c₀ : ℝ)) ≤ 0 := by
      have hev := hreal (-(c₀ : ℝ))
      have hring : (1 + (c₀ : ℝ) * -(c₀ : ℝ)) - (-(c₀ : ℝ)) ^ d * ((c₀ : ℝ) + -(c₀ : ℝ)) =
          1 - (c₀ : ℝ) ^ 2 := by ring
      rw [hring] at hev
      nlinarith
    have hev_lo : 0 ≤ (P.map (Int.castRingHom ℝ)).eval (-((c₀ : ℝ) + 1)) := by
      have hev := hreal (-((c₀ : ℝ) + 1))
      have heven_pow : (-((c₀ : ℝ) + 1)) ^ d = ((c₀ : ℝ) + 1) ^ d :=
        hP.evenDeg.neg_pow ((c₀ : ℝ) + 1)
      rw [heven_pow] at hev
      have hpow_ge : ((c₀ : ℝ) + 1) ^ 2 ≤ ((c₀ : ℝ) + 1) ^ d :=
        pow_le_pow_right₀ (by linarith) hP.twoLeDeg
      nlinarith
    obtain ⟨x, hxIcc, hxroot⟩ :=
      exists_real_root_Icc_of_sign_change_rev P
        (u := -((c₀ : ℝ) + 1)) (v := -(c₀ : ℝ)) (by linarith) hev_lo hev_hi
    have hxabs : (c₀ : ℝ) - 1 ≤ |x| := by
      have hxv : x ≤ -(c₀ : ℝ) := hxIcc.2
      rw [abs_of_nonpos (by linarith)]
      linarith
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (c₀ : ℝ))]
    exact hxabs.trans (abs_le_intMahlerMeasure_of_real_eval_eq_zero hP.monic hxroot)
  · set b : ℤ := -c₀
    have hb3 : 3 ≤ b := by
      rw [abs_of_neg hneg] at hc₀
      exact hc₀
    have hbR : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3
    have hc_eq : (c₀ : ℝ) = -(b : ℝ) := by dsimp [b]; push_cast; ring
    have hev_hi : 0 ≤ (P.map (Int.castRingHom ℝ)).eval (b : ℝ) := by
      have hev := hreal (b : ℝ)
      rw [hc_eq] at hev
      nlinarith
    have hev_lo : (P.map (Int.castRingHom ℝ)).eval ((b : ℝ) - 1) ≤ 0 := by
      have hev := hreal ((b : ℝ) - 1)
      rw [hc_eq] at hev
      have hpow4 : ((b : ℝ) - 1) ^ 4 ≤ ((b : ℝ) - 1) ^ d :=
        pow_le_pow_right₀ (by linarith) hd4
      have h4_gt : (b : ℝ) ^ 2 - (b : ℝ) - 1 < ((b : ℝ) - 1) ^ 4 := by
        have hsq2 : (4 : ℝ) * ((b : ℝ) - 1) ^ 2 ≤ ((b : ℝ) - 1) ^ 4 := by
          have hb1_sq : (4 : ℝ) ≤ ((b : ℝ) - 1) ^ 2 := by nlinarith
          nlinarith [sq_nonneg ((b : ℝ) - 1)]
        nlinarith [sq_nonneg ((b : ℝ) - 3)]
      nlinarith
    obtain ⟨x, hxIcc, hxroot⟩ :=
      exists_real_root_Icc_of_sign_change P
        (u := (b : ℝ) - 1) (v := (b : ℝ)) (by linarith) hev_lo hev_hi
    have hxabs : (b : ℝ) - 1 ≤ |x| := by
      have hux : (b : ℝ) - 1 ≤ x := hxIcc.1
      rw [abs_of_nonneg (by linarith)]
      exact hux
    have habs_eq : |(c₀ : ℝ)| = (b : ℝ) := by
      rw [hc_eq, abs_neg, abs_of_nonneg (by linarith)]
    rw [habs_eq]
    exact hxabs.trans (abs_le_intMahlerMeasure_of_real_eval_eq_zero hP.monic hxroot)

/-! ## Universal quadratic `δ - 2` bound and Thue-lift resultant dichotomy -/

/-- Every quadratic `P ∈ 𝒫_{m, r}` (`m ≥ 1`) satisfies `M(P) ≥ max(2, δ(m, r) - 2)`. -/
theorem quadratic_single_class_mahlerMeasure_ge_delta {m : ℕ} {r : ℤ} {P : ℤ[X]}
    (hm : 1 ≤ m) (hP : InSingleResidueClass (m : ℤ) r P) (hdeg2 : P.natDegree = 1 + 1) :
    max (2 : ℝ) ((singleClassDelta m r : ℝ) - 2) ≤ intMahlerMeasure P := by
  obtain ⟨habs3, hquad⟩ := quadratic_lehmerCandidate_mahlerMeasure_ge hP.1 hdeg2
  rcases hP.2 1 le_rfl (by omega) with ⟨t, ht⟩
  obtain ⟨hmin, _, _, _⟩ := exists_shift_eq_singleClassDelta hm r
  have hdelta_le : (singleClassDelta m r : ℤ) ≤ |P.coeff 1 - 1| := by
    have heq : P.coeff 1 - 1 = r - 1 + t * (m : ℤ) := by linarith
    rw [heq]
    exact hmin t
  have habs_coeff : (singleClassDelta m r : ℤ) - 1 ≤ |P.coeff 1| := by
    have htri : |P.coeff 1 - 1| ≤ |P.coeff 1| + |(1 : ℤ)| := abs_sub (P.coeff 1) 1
    have h1 : |(1 : ℤ)| = 1 := rfl
    omega
  have habs3R : (3 : ℝ) ≤ ((|P.coeff 1| : ℤ) : ℝ) := by exact_mod_cast habs3
  have habsDR : (singleClassDelta m r : ℝ) - 1 ≤ ((|P.coeff 1| : ℤ) : ℝ) := by
    have hcast : (((singleClassDelta m r : ℤ) - 1 : ℤ) : ℝ) ≤ ((|P.coeff 1| : ℤ) : ℝ) := by
      exact_mod_cast habs_coeff
    simpa using hcast
  push_cast at habs3R habsDR
  exact max_le (by linarith) (by linarith)

lemma four_term_lift_natDegree_le (c₀ c₁ c_d c_d1 : ℤ) {d : ℕ} (hd1 : 1 ≤ d) :
    (C c₀ + C c₁ * X + C c_d * X ^ d + C c_d1 * X ^ (d + 1) : ℤ[X]).natDegree ≤ d + 1 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [natDegree_C]; exact Nat.zero_le _
      · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; omega)
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
  · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])

private lemma thue_lift_deg_and_coeffs (u v : ℤ) {d : ℕ} (hd2 : 2 ≤ d) :
    let T : ℤ[X] := (C u + C v * X) - X ^ d * (C v + C u * X)
    T.natDegree ≤ d + 1 ∧ T.coeff 0 = u ∧ T.coeff 1 = v ∧ T.coeff (d + 1) = -u := by
  intro T
  have hexp : T = C u + C v * X + C (-v) * X ^ d + C (-u) * X ^ (d + 1) := by
    dsimp [T]; rw [pow_succ]; simp [sub_eq_add_neg]; ring
  have hdeg : T.natDegree ≤ d + 1 := by
    rw [hexp]; exact four_term_lift_natDegree_le u v (-v) (-u) (by omega)
  have hc0 : T.coeff 0 = u := by
    rw [hexp, coeff_add, coeff_add, coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero,
      coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero,
      coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero]
    ring
  have hc1 : T.coeff 1 = v := by
    rw [hexp, coeff_add, coeff_add, coeff_add, coeff_C_of_ne_zero one_ne_zero,
      coeff_C_mul, coeff_X_one, mul_one,
      coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero,
      coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero]
    ring
  have hcd1 : T.coeff (d + 1) = -u := by
    rw [hexp, coeff_add, coeff_add, coeff_add, coeff_C_of_ne_zero (by omega),
      coeff_C_mul, coeff_X, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero,
      coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero,
      coeff_C_mul, coeff_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
    ring
  exact ⟨hdeg, hc0, hc1, hcd1⟩

private lemma thue_lift_eq_mul_of_resultant_eq_zero {P : ℤ[X]} {u v : ℤ}
    (hP : IsLehmerCandidate P) (hu : 1 ≤ u)
    (hres0 : P.resultant ((C u + C v * X) - X ^ P.natDegree * (C v + C u * X))
      P.natDegree (P.natDegree + 1) = 0) :
    v = u * (P.coeff 1 - 1) ∧
      (1 + C (P.coeff 1 - 1) * X) - X ^ P.natDegree * (C (P.coeff 1 - 1) + X) =
        P * (1 - X) := by
  let φQ := Int.castRingHom ℚ
  let φC := Int.castRingHom ℂ
  set d : ℕ := P.natDegree
  set T : ℤ[X] := (C u + C v * X) - X ^ d * (C v + C u * X)
  obtain ⟨hTdeg, hT0, hT1, hTd1⟩ := thue_lift_deg_and_coeffs u v hP.twoLeDeg
  have hprod : ((((P.map φC).roots).map (T.map φC).eval).prod : ℂ) = 0 := by
    rw [← complex_resultant_eq_prod_eval_of_monic P T (d + 1) hP.monic hTdeg, hres0, Int.cast_zero]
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
  have hTQ_deg : (T.map φQ).natDegree = d + 1 := by
    refine le_antisymm (natDegree_map_le.trans hTdeg) (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [coeff_map, hTd1]
    simp only [φQ, eq_intCast]
    exact_mod_cast (show -u ≠ 0 by omega)
  have hL_ne : L ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hL; rw [hL, natDegree_zero] at hTQ_deg; omega
  have hL_deg : L.natDegree = 1 := by
    have hmul := Polynomial.natDegree_mul (hP.monic.map φQ).ne_zero hL_ne
    rw [← hL, hTQ_deg, hP.monic.natDegree_map φQ] at hmul
    omega
  have hL_form : L = C (L.coeff 1) * X + C (L.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hL_deg.le
  have hL0 : L.coeff 0 = (u : ℚ) := by
    have hc0 := congrArg (fun F : ℚ[X] ↦ F.coeff 0) hL
    simp only [mul_coeff_zero, coeff_map, hP.coeff_zero_eq_one, eq_intCast,
      Int.cast_one, one_mul] at hc0
    rw [hT0] at hc0
    exact hc0.symm
  have hL1 : L.coeff 1 = -(u : ℚ) := by
    have hlead : (T.map φQ).leadingCoeff = (P.map φQ).leadingCoeff * L.leadingCoeff := by
      rw [hL, Polynomial.leadingCoeff_mul]
    rw [← Polynomial.coeff_natDegree, hTQ_deg, coeff_map, hTd1,
      (hP.monic.map φQ).leadingCoeff, one_mul, ← Polynomial.coeff_natDegree, hL_deg] at hlead
    simpa [φQ] using hlead.symm
  have hL_eq : L = ((C u * (1 - X) : ℤ[X]).map φQ) := by
    rw [hL_form, hL1, hL0]
    have hrhs : ((C u * (1 - X) : ℤ[X]).map φQ) = C (u : ℚ) * (1 - X) := by simp [φQ]
    rw [hrhs, map_neg]; ring
  rw [hL_eq, ← Polynomial.map_mul] at hL
  have hTZ : T = P * (C u * (1 - X)) := Polynomial.map_injective φQ φQ.injective_int hL
  have hv_eq : v = u * (P.coeff 1 - 1) := by
    have hc1 := congrArg (fun F : ℤ[X] ↦ F.coeff 1) hTZ
    have hrw : P * (C u * (1 - X)) = C u * P - C u * (P * X) := by ring
    rw [hT1, hrw, coeff_sub, coeff_C_mul, coeff_C_mul, Polynomial.coeff_mul_X P 0,
      hP.coeff_zero_eq_one] at hc1
    linarith
  refine ⟨hv_eq, ?_⟩
  set c₀ : ℤ := P.coeff 1 - 1
  have hCu_mul : C u * ((1 + C c₀ * X) - X ^ d * (C c₀ + X)) = C u * (P * (1 - X)) := by
    calc
      C u * ((1 + C c₀ * X) - X ^ d * (C c₀ + X))
          = (C u + C (u * c₀) * X) - X ^ d * (C (u * c₀) + C u * X) := by
            simp only [map_mul]; ring
      _ = T := by dsimp [T, c₀]; rw [← hv_eq]
      _ = P * (C u * (1 - X)) := hTZ
      _ = C u * (P * (1 - X)) := by ring
  have hCu_ne : (C u : ℤ[X]) ≠ 0 := C_ne_zero.mpr (by omega)
  exact mul_left_cancel₀ hCu_ne hCu_mul

/-- **Thue Single-Class Degree-`≥ 4` Dichotomy (`m ≥ 2`)**:
For every modulus `m ≥ 2`, residue `r ∈ ℤ`, and `P ∈ 𝒫_{m, r}` of even degree `d ≥ 4`, EITHER:
* `singleClassDelta m r ≤ Nat.sqrt m` and `(1 + c₀ X) - X^d (c₀ + X) = P * (1 - X)` for
  `c₀ = P.coeff 1 - 1` with `singleClassDelta m r ≤ |c₀| ≤ Nat.sqrt m`; OR
* `((m : ℝ) / (4 * (Nat.sqrt m : ℝ))) ^ d ≤ (intMahlerMeasure P) ^ (d + 1)`. -/
theorem thue_single_class_deg4_dichotomy {m : ℕ} {r : ℤ} {P : ℤ[X]}
    (hm : 2 ≤ m) (hP : InSingleResidueClass (m : ℤ) r P) (hd4 : 4 ≤ P.natDegree) :
    (singleClassDelta m r ≤ Nat.sqrt m ∧
      (singleClassDelta m r : ℤ) ≤ |P.coeff 1 - 1| ∧
      |P.coeff 1 - 1| ≤ (Nat.sqrt m : ℤ) ∧
      (1 + C (P.coeff 1 - 1) * X) - X ^ P.natDegree * (C (P.coeff 1 - 1) + X) = P * (1 - X)) ∨
    (((m : ℝ) / (4 * (Nat.sqrt m : ℝ))) ^ P.natDegree ≤
      (intMahlerMeasure P) ^ (P.natDegree + 1)) := by
  set K : ℕ := Nat.sqrt m
  set d : ℕ := P.natDegree
  set c : ℤ := singleClassCenteredShift m r
  obtain ⟨hmin, _, _, hcdvd⟩ := exists_shift_eq_singleClassDelta (by omega : 1 ≤ m) r
  obtain ⟨u, v, hu1, huK, hvK, huv_dvd⟩ := thue_pigeonhole_congruence hm c
  set T : ℤ[X] := (C u + C v * X) - X ^ d * (C v + C u * X)
  by_cases hres0 : P.resultant T d (d + 1) = 0
  · left
    obtain ⟨hv_eq, hfac⟩ := thue_lift_eq_mul_of_resultant_eq_zero hP.1 hu1 hres0
    rcases hP.2 1 le_rfl (by omega) with ⟨t, ht⟩
    have hdelta_le : (singleClassDelta m r : ℤ) ≤ |P.coeff 1 - 1| := by
      have heq : P.coeff 1 - 1 = r - 1 + t * (m : ℤ) := by linarith
      rw [heq]
      exact hmin t
    have hc0_le_K : |P.coeff 1 - 1| ≤ (K : ℤ) := by
      have hmul_le : |u * (P.coeff 1 - 1)| ≤ (K : ℤ) := hv_eq ▸ hvK
      rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ u)] at hmul_le
      have h1 : |P.coeff 1 - 1| ≤ u * |P.coeff 1 - 1| :=
        le_mul_of_one_le_left (abs_nonneg _) hu1
      exact h1.trans hmul_le
    have hdelta_le_K : singleClassDelta m r ≤ K := by
      exact_mod_cast (hdelta_le.trans hc0_le_K)
    exact ⟨hdelta_le_K, hdelta_le, hc0_le_K, hfac⟩
  · right
    obtain ⟨Q₀, hQ₀⟩ := single_class_general_telescoping_mod hP
    rcases hcdvd with ⟨q₁, hq₁⟩
    rcases huv_dvd with ⟨q₂, hq₂⟩
    have hT_mod : ∃ QT : ℤ[X], T = C (m : ℤ) * QT + P * (C u * (1 - X)) := by
      refine ⟨C u * Q₀ - (C u * C q₁ + C q₂) * (X - X ^ d), ?_⟩
      have hCrm1 : C (r - 1) = C c + C (m : ℤ) * C q₁ := by
        have : r - 1 = c + (m : ℤ) * q₁ := by linarith
        rw [this, map_add, map_mul]
      have hCv : C v = C u * C c - C (m : ℤ) * C q₂ := by
        have : v = u * c - (m : ℤ) * q₂ := by linarith
        rw [this, map_sub, map_mul, map_mul]
      calc
        T = C u * ((1 + C (r - 1) * X) - X ^ d * (C (r - 1) + X)) -
              C (m : ℤ) * ((C u * C q₁ + C q₂) * (X - X ^ d)) := by
            dsimp [T]
            rw [hCrm1, hCv]
            ring
        _ = C u * (C (m : ℤ) * Q₀ + P * (1 - X)) -
              C (m : ℤ) * ((C u * C q₁ + C q₂) * (X - X ^ d)) := by rw [hQ₀]
        _ = C (m : ℤ) * (C u * Q₀ - (C u * C q₁ + C q₂) * (X - X ^ d)) +
              P * (C u * (1 - X)) := by ring
    rcases hT_mod with ⟨QT, hQT⟩
    have hTdeg : T.natDegree ≤ d + 1 := (thue_lift_deg_and_coeffs u v hP.1.twoLeDeg).1
    have hu1mX : (C u * (1 - X) : ℤ[X]).natDegree + P.natDegree ≤ d + 1 := by
      have hle1 : (C u * (1 - X) : ℤ[X]).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans (by simpa using cyclotomic_binomial_sub_natDegree_le 1 1)
      omega
    have hres_dvd := pow_dvd_resultant_of_mod_mul P T (C u * (1 - X)) QT (m : ℤ) (d + 1) hu1mX hQT
    have hres_ge := pow_le_abs_resultant_of_dvd (by omega : (0 : ℤ) < (m : ℤ)) hres_dvd hres0
    have hK_pos : (0 : ℝ) < 4 * (K : ℝ) := by
      have hK1 : 1 ≤ K := le_nat_sqrt_of_sq_le (by omega : 1 * 1 ≤ m)
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      linarith
    have hu_abs : |(u : ℝ)| = (u : ℝ) :=
      abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ u))
    have hT_sup : ∀ z : ℂ, ‖z‖ = 1 → ‖(T.map (Int.castRingHom ℂ)).eval z‖ ≤ 4 * (K : ℝ) := by
      intro z hz
      have hzd : ‖z ^ d‖ = 1 := by rw [norm_pow, hz, one_pow]
      have hev : (T.map (Int.castRingHom ℂ)).eval z =
          ((u : ℂ) + (v : ℂ) * z) - z ^ d * ((v : ℂ) + (u : ℂ) * z) := by
        dsimp [T]; simp
      rw [hev]
      have h1 : ‖(u : ℂ) + (v : ℂ) * z‖ ≤ (u : ℝ) + |(v : ℝ)| := by
        calc
          ‖(u : ℂ) + (v : ℂ) * z‖ ≤ ‖(u : ℂ)‖ + ‖(v : ℂ) * z‖ := norm_add_le _ _
          _ = |(u : ℝ)| + |(v : ℝ)| := by
            rw [norm_mul, hz, mul_one, Complex.norm_intCast, Complex.norm_intCast]
          _ = (u : ℝ) + |(v : ℝ)| := by rw [hu_abs]
      have h2 : ‖z ^ d * ((v : ℂ) + (u : ℂ) * z)‖ ≤ |(v : ℝ)| + (u : ℝ) := by
        rw [norm_mul, hzd, one_mul]
        calc
          ‖(v : ℂ) + (u : ℂ) * z‖ ≤ ‖(v : ℂ)‖ + ‖(u : ℂ) * z‖ := norm_add_le _ _
          _ = |(v : ℝ)| + |(u : ℝ)| := by
            rw [norm_mul, hz, mul_one, Complex.norm_intCast, Complex.norm_intCast]
          _ = |(v : ℝ)| + (u : ℝ) := by rw [hu_abs]
      have huKR : (u : ℝ) ≤ (K : ℝ) := by exact_mod_cast huK
      have hvKR : |(v : ℝ)| ≤ (K : ℝ) := by
        have : ((|v| : ℤ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hvK
        simpa using this
      have hsub := norm_sub_le ((u : ℂ) + (v : ℂ) * z) (z ^ d * ((v : ℂ) + (u : ℂ) * z))
      linarith
    have hres_le := abs_resultant_le_sup_pow_mul_intMahlerMeasure_pow P T (d + 1)
      hP.1.monic hTdeg hK_pos.le hT_sup
    rw [div_pow, div_le_iff₀ (pow_pos hK_pos d), mul_comm ((intMahlerMeasure P) ^ (d + 1))]
    exact hres_ge.trans hres_le

/-- **Theorem 1A — Cap-Free High-`δ` Power Law (`Nat.sqrt m < singleClassDelta m r`, `m ≥ 17`)**:
Whenever `m ≥ 17` and `Nat.sqrt m < singleClassDelta m r`, EVERY `P ∈ 𝒫_{m, r}` (of ANY even
degree `d ≥ 2`, with no quadratic cap) satisfies
`((m : ℝ) / (4 * (Nat.sqrt m : ℝ))) ^ (4 / 5) ≤ intMahlerMeasure P` and
`(Real.sqrt m / 4) ^ (4 / 5) ≤ intMahlerMeasure P`. -/
theorem thue_single_class_high_delta_mahler_bound {m : ℕ} {r : ℤ} {P : ℤ[X]}
    (hm : 17 ≤ m) (hdelta : Nat.sqrt m < singleClassDelta m r)
    (hP : InSingleResidueClass (m : ℤ) r P) :
    ((m : ℝ) / (4 * (Nat.sqrt m : ℝ))) ^ ((4 : ℝ) / 5) ≤ intMahlerMeasure P ∧
      (Real.sqrt (m : ℝ) / 4) ^ ((4 : ℝ) / 5) ≤ intMahlerMeasure P := by
  set K : ℕ := Nat.sqrt m
  have h4K_lt : 4 * K < m := four_mul_sqrt_lt_of_seventeen_le hm
  have hK4 : 4 ≤ K := le_nat_sqrt_of_sq_le (by omega : 4 * 4 ≤ m)
  have hbase_ge1 : (1 : ℝ) ≤ (m : ℝ) / (4 * (K : ℝ)) := by
    have hpos : (0 : ℝ) < 4 * (K : ℝ) := by
      have : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
      linarith
    rw [one_le_div hpos]
    have : ((4 * K : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h4K_lt.le
    simpa using this
  have hmain : ((m : ℝ) / (4 * (K : ℝ))) ^ ((4 : ℝ) / 5) ≤ intMahlerMeasure P := by
    rcases eq_or_lt_of_le hP.1.twoLeDeg with hdeg2 | hdeg_gt2
    · have hquad := quadratic_single_class_mahlerMeasure_ge_delta (by omega : 1 ≤ m) hP hdeg2.symm
      have hK1_le : (K : ℝ) - 1 ≤ (singleClassDelta m r : ℝ) - 2 := by
        have : K + 1 ≤ singleClassDelta m r := hdelta
        have hR : ((K + 1 : ℕ) : ℝ) ≤ (singleClassDelta m r : ℝ) := by exact_mod_cast this
        push_cast at hR
        linarith
      have hbase_le_K1 : (m : ℝ) / (4 * (K : ℝ)) ≤ (K : ℝ) - 1 := by
        have hm_le : m ≤ K * K + 2 * K := by
          have hlt : m < (K + 1) * (K + 1) := Nat.lt_succ_sqrt m
          nlinarith
        have hmR : (m : ℝ) ≤ ((K * K + 2 * K : ℕ) : ℝ) := by exact_mod_cast hm_le
        push_cast at hmR
        have hKR : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have hrpow_le : ((m : ℝ) / (4 * (K : ℝ))) ^ ((4 : ℝ) / 5) ≤ (m : ℝ) / (4 * (K : ℝ)) :=
        Real.rpow_le_self_of_one_le hbase_ge1 (by norm_num)
      have hle_max : (K : ℝ) - 1 ≤ max (2 : ℝ) ((singleClassDelta m r : ℝ) - 2) :=
        hK1_le.trans (le_max_right _ _)
      exact (hrpow_le.trans (hbase_le_K1.trans hle_max)).trans hquad
    · have hd4 : 4 ≤ P.natDegree := by rcases hP.1.evenDeg with ⟨t, ht⟩; omega
      rcases thue_single_class_deg4_dichotomy (by omega : 2 ≤ m) hP hd4 with hlow | hpow
      · exact (Nat.not_le_of_gt hdelta hlow.1).elim
      · have hrpow_d := rpow_le_of_pow_le_pow hbase_ge1 hP.1.intMahlerMeasure_pos
          (by omega) hpow
        have hexp : (4 : ℝ) / 5 ≤ (P.natDegree : ℝ) / ((P.natDegree + 1 : ℕ) : ℝ) := by
          have hd4R : (4 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hd4
          rw [Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by norm_num) (by linarith)]
          linarith
        exact (Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp).trans hrpow_d
  refine ⟨hmain, ?_⟩
  have hsqrt_ge : Real.sqrt (m : ℝ) / 4 ≤ (m : ℝ) / (4 * (K : ℝ)) := by
    have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have : K * K ≤ m := Nat.sqrt_le m
      have hR : ((K * K : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      push_cast at hR
      nlinarith
    have hKpos : (0 : ℝ) < (K : ℝ) := by
      have : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
      linarith
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hm_eq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  exact (Real.rpow_le_rpow (by positivity) hsqrt_ge (by positivity)).trans hmain

/-- **Theorem 1B — Unbounded `δ`-Growth Law Across All Single-Class Families (`m ≥ 17`, `δ ≥ 3`)**:
For every modulus `m ≥ 17`, residue `r ∈ ℤ` with `3 ≤ singleClassDelta m r`, and `P ∈ 𝒫_{m, r}`,
`min (max 2 (δ - 2)) ((m / (4 * Nat.sqrt m)) ^ (4 / 5)) ≤ intMahlerMeasure P` (and hence also
`min (max 2 (δ - 2)) ((Real.sqrt (2 * δ) / 4) ^ (4 / 5)) ≤ intMahlerMeasure P`; the second bound
exceeds `1` for `δ ≥ 9` and tends to `+∞` as `δ(m, r) → +∞`, breaking Jha–Thangadurai Corollary 1.1's
`3 / 2` ceiling). -/
theorem thue_single_class_unbounded_delta_growth {m : ℕ} {r : ℤ} {P : ℤ[X]}
    (hm : 17 ≤ m) (hdelta3 : 3 ≤ singleClassDelta m r)
    (hP : InSingleResidueClass (m : ℤ) r P) :
    min (max (2 : ℝ) ((singleClassDelta m r : ℝ) - 2))
        (((m : ℝ) / (4 * (Nat.sqrt m : ℝ))) ^ ((4 : ℝ) / 5)) ≤ intMahlerMeasure P ∧
      min (max (2 : ℝ) ((singleClassDelta m r : ℝ) - 2))
        ((Real.sqrt (2 * (singleClassDelta m r : ℝ)) / 4) ^ ((4 : ℝ) / 5)) ≤
          intMahlerMeasure P := by
  set K : ℕ := Nat.sqrt m
  set δ : ℕ := singleClassDelta m r
  have h4K_lt : 4 * K < m := four_mul_sqrt_lt_of_seventeen_le hm
  have hK4 : 4 ≤ K := le_nat_sqrt_of_sq_le (by omega : 4 * 4 ≤ m)
  have hbase_ge1 : (1 : ℝ) ≤ (m : ℝ) / (4 * (K : ℝ)) := by
    have hpos : (0 : ℝ) < 4 * (K : ℝ) := by
      have : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
      linarith
    rw [one_le_div hpos]
    have : ((4 * K : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h4K_lt.le
    simpa using this
  have hfirst :
      min (max (2 : ℝ) ((δ : ℝ) - 2)) (((m : ℝ) / (4 * (K : ℝ))) ^ ((4 : ℝ) / 5)) ≤
        intMahlerMeasure P := by
    rcases eq_or_lt_of_le hP.1.twoLeDeg with hdeg2 | hdeg_gt2
    · exact (min_le_left _ _).trans
        (quadratic_single_class_mahlerMeasure_ge_delta (by omega : 1 ≤ m) hP hdeg2.symm)
    · have hd4 : 4 ≤ P.natDegree := by rcases hP.1.evenDeg with ⟨t, ht⟩; omega
      rcases thue_single_class_deg4_dichotomy (by omega : 2 ≤ m) hP hd4 with hlow | hpow
      · have hc0_ge3 : 3 ≤ |P.coeff 1 - 1| := by
          have h3 : (3 : ℤ) ≤ (δ : ℤ) := by exact_mod_cast hdelta3
          exact h3.trans hlow.2.1
        have hcomp := comparison_poly_mahlerMeasure_ge hP.1 hd4 hc0_ge3 hlow.2.2.2
        have hδ_le_c0 : (δ : ℝ) ≤ |((P.coeff 1 - 1 : ℤ) : ℝ)| := by
          have : ((δ : ℤ) : ℝ) ≤ ((|P.coeff 1 - 1| : ℤ) : ℝ) := by exact_mod_cast hlow.2.1
          simpa using this
        have hδ3R : (3 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hdelta3
        have hmax_le : max (2 : ℝ) ((δ : ℝ) - 2) ≤ |((P.coeff 1 - 1 : ℤ) : ℝ)| - 1 :=
          max_le (by linarith) (by linarith)
        exact (min_le_left _ _).trans (hmax_le.trans hcomp)
      · have hrpow_d := rpow_le_of_pow_le_pow hbase_ge1 hP.1.intMahlerMeasure_pos
          (by omega) hpow
        have hexp : (4 : ℝ) / 5 ≤ (P.natDegree : ℝ) / ((P.natDegree + 1 : ℕ) : ℝ) := by
          have hd4R : (4 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hd4
          rw [Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by norm_num) (by linarith)]
          linarith
        have hM := (Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp).trans hrpow_d
        exact (min_le_right _ _).trans hM
  refine ⟨hfirst, ?_⟩
  have h2δ_le_m : 2 * δ ≤ m := (exists_shift_eq_singleClassDelta (by omega : 1 ≤ m) r).2.2.1
  have h2δR : 2 * (δ : ℝ) ≤ (m : ℝ) := by
    have : ((2 * δ : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2δ_le_m
    simpa using this
  have hsqrt_le : Real.sqrt (2 * (δ : ℝ)) / 4 ≤ (m : ℝ) / (4 * (K : ℝ)) := by
    have h1 : Real.sqrt (2 * (δ : ℝ)) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt h2δR
    have hK_le : (K : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have : K * K ≤ m := Nat.sqrt_le m
      have hR : ((K * K : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      push_cast at hR
      nlinarith
    have hKpos : (0 : ℝ) < (K : ℝ) := by
      have : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
      linarith
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hm_eq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have hrpow_le :
      (Real.sqrt (2 * (δ : ℝ)) / 4) ^ ((4 : ℝ) / 5) ≤
        ((m : ℝ) / (4 * (K : ℝ))) ^ ((4 : ℝ) / 5) :=
    Real.rpow_le_rpow (by positivity) hsqrt_le (by positivity)
  exact (min_le_min_left _ hrpow_le).trans hfirst


end TruthMines.LehmerMahlerThueAndBiluFreeBounds
