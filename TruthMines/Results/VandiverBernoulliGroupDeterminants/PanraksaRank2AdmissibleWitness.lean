module

public import TruthMines.Results.VandiverBernoulliGroupDeterminants.RaabePolynomialAndUniformBounds
public import TruthMines.Results.VandiverBernoulliGroupDeterminants.ProjectiveLineFourierAndPrime5Witness
public import TruthMines.Results.VandiverBernoulliGroupDeterminants.CircularUnitsAndRank2FullTail

/-!
# Panraksa's Admissible Rank-2 Construction and Augmentation-Matched `C_p × C_p` Witnesses (`p ≥ 7`)

This module formalizes Chatchawan Panraksa's Proposition 4.8 (*Bernoulli numbers and the integer
group determinants of `C_p × C_p`*, `arXiv:2610.15262v2`, §4, pp. 12–14) directly in the integral
cyclic group ring `(ZMod p → ℤ)` with exact augmentation-matched lifting, and combines it with our
coupled Raabe threshold bound `bernoulli_admissible_threshold_le_raabe` to construct unconditional
augmentation-matched `C_p^2` witnesses (`∑ x, v x = p^2`, `groupDet v = p^{p + 3 + 2 r_p}`) for
every prime `p ≥ 7`, supplying the rank-2 input required by the higher-rank transfer in
`HigherRankFullTailBounds.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.VandiverBernoulliGroupDeterminants

open scoped BigOperators
open TruthMines.Core.GroupTheory (det_circulant_comp_addEquiv prod_zmod_one_sub_pow_isPrimitiveRoot sum_zmod_pow_primitiveRoot_eq_zero exists_charZero_primitiveRoot_pos)
open Finset Polynomial PowerSeries

/-! ## Power Sums over `ZMod p` -/

/-- For any prime `p` and `k < p - 1`, `∑ b : ZMod p, b ^ k = 0`. -/
theorem zmod_sum_pow_lt {p k : ℕ} [Fact p.Prime] (hk : k < p - 1) :
    (∑ b : ZMod p, b ^ k) = 0 := by
  classical
  have hp : p.Prime := Fact.out
  cases k with
  | zero =>
    simp [ZMod.card]
  | succ k =>
    let P : (ZMod p)[X] := Polynomial.X ^ (k + 1) - Polynomial.C 1
    have hmon : P.Monic := Polynomial.monic_X_pow_sub_C (1 : ZMod p) (by omega)
    have hdeg : P.natDegree = k + 1 := Polynomial.natDegree_X_pow_sub_C
    have hnot_all_roots : ∃ a ∈ (Finset.univ.erase (0 : ZMod p)), P.eval a ≠ 0 := by
      by_contra hall
      have hall' : ∀ a ∈ Finset.univ.erase (0 : ZMod p), P.eval a = 0 :=
        fun a ha => Decidable.not_not.mp fun hne => hall ⟨a, ha, hne⟩
      have hsub : (Finset.univ.erase (0 : ZMod p)).val ≤ P.roots := by
        rw [Multiset.le_iff_count]
        intro a
        by_cases ha : a ∈ Finset.univ.erase (0 : ZMod p)
        · rw [Finset.mem_def] at ha
          rw [Multiset.count_eq_one_of_mem (Finset.univ.erase (0 : ZMod p)).nodup ha]
          exact Nat.succ_le_of_lt (Multiset.count_pos.mpr
            ((Polynomial.mem_roots hmon.ne_zero).mpr (hall' a ha)))
        · rw [Finset.mem_def] at ha
          rw [Multiset.count_eq_zero.mpr ha]
          exact Nat.zero_le _
      have hcard_le : (Finset.univ.erase (0 : ZMod p)).card ≤ P.natDegree :=
        le_trans (Multiset.card_le_card hsub) (Polynomial.card_roots' P)
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
        hdeg] at hcard_le
      omega
    rcases hnot_all_roots with ⟨a, ha_mem, ha_eval⟩
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha_mem).1
    have hak_ne : a ^ (k + 1) - 1 ≠ 0 := by
      simpa [P] using ha_eval
    let ea : ZMod p ≃ ZMod p :=
      { toFun := fun b => a * b
        invFun := fun b => a⁻¹ * b
        left_inv := fun b => inv_mul_cancel_left₀ ha0 b
        right_inv := fun b => mul_inv_cancel_left₀ ha0 b }
    have hinv : a ^ (k + 1) * (∑ b : ZMod p, b ^ (k + 1)) = ∑ b : ZMod p, b ^ (k + 1) := by
      rw [Finset.mul_sum]
      conv_rhs => rw [← Equiv.sum_comp ea (fun b => b ^ (k + 1))]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [ea, Equiv.coe_fn_mk]
      rw [mul_pow]
    have hzero : (a ^ (k + 1) - 1) * (∑ b : ZMod p, b ^ (k + 1)) = 0 := by
      rw [sub_mul, one_mul, hinv, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left hak_ne

/-- For any prime `p`, `∑ b : ZMod p, b ^ (p - 1) = -1`. -/
theorem zmod_sum_pow_sub_one {p : ℕ} [Fact p.Prime] :
    (∑ b : ZMod p, b ^ (p - 1)) = -1 := by
  classical
  have hp : p.Prime := Fact.out
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  have h0 : (0 : ZMod p) ^ (p - 1) = 0 := zero_pow (by have := hp.two_le; omega)
  have h1 : ∀ b ∈ Finset.univ.erase (0 : ZMod p), b ^ (p - 1) = 1 :=
    fun b hb => ZMod.pow_card_sub_one_eq_one (Finset.mem_erase.mp hb).1
  rw [h0, zero_add, Finset.sum_congr rfl h1, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
    nsmul_eq_mul, mul_one, Nat.cast_sub hp.pos, ZMod.natCast_self, zero_sub, Nat.cast_one]

/-! ## Mod-`p` Projective-Line Reconstruction Criterion via `cycSeries` -/

private theorem zmod_point_eq_from_cycSeries {p : ℕ} [Fact p.Prime]
    (w : ZMod p → ℤ) (haug : (cycAug w : ZMod p) = 0) (z : ZMod p) :
    (w z : ZMod p) =
      -∑ k ∈ Finset.range p,
        ((k.factorial : ZMod p) * (((p - 1).choose k : ℕ) : ZMod p) * (-1 : ZMod p) ^ (p - 1 - k)) *
          PowerSeries.coeff k (cycSeries p w) * z ^ (p - 1 - k) := by
  classical
  have hp : p.Prime := Fact.out
  have hp1_ne : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hind : (w z : ZMod p) =
      ∑ t : ZMod p, (w t : ZMod p) * (1 - (t - z) ^ (p - 1)) := by
    rw [Finset.sum_eq_single z]
    · rw [sub_self, zero_pow hp1_ne, sub_zero, mul_one]
    · intro t _ htz
      have hne : t - z ≠ 0 := sub_ne_zero.mpr htz
      rw [ZMod.pow_card_sub_one_eq_one hne, sub_self, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ z))
  have hsplit : (∑ t : ZMod p, (w t : ZMod p) * (1 - (t - z) ^ (p - 1))) =
      (cycAug w : ZMod p) - ∑ t : ZMod p, (w t : ZMod p) * (t - z) ^ (p - 1) := by
    unfold cycAug
    rw [Int.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hind, hsplit, haug, zero_sub]
  congr 1
  have hexp : ∀ t : ZMod p,
      (w t : ZMod p) * (t - z) ^ (p - 1) =
        ∑ k ∈ Finset.range p,
          (((w t : ZMod p) * t ^ k) *
            ((((p - 1).choose k : ℕ) : ZMod p) * (-1 : ZMod p) ^ (p - 1 - k) * z ^ (p - 1 - k))) := by
    intro t
    have hrange : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
    have hbinom := add_pow t (-z) (p - 1)
    rw [← sub_eq_add_neg, hrange] at hbinom
    rw [hbinom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hneg_pow : (-z) ^ (p - 1 - k) = (-1 : ZMod p) ^ (p - 1 - k) * z ^ (p - 1 - k) := by
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [hneg_pow]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_lt : k < p := Finset.mem_range.mp hk
  rw [← Finset.sum_mul]
  have hfk : (k.factorial : ZMod p) ≠ 0 := fac_ne_zero_zmod_of_lt hk_lt
  have hmom : (∑ t : ZMod p, (w t : ZMod p) * t ^ k) =
      (k.factorial : ZMod p) * PowerSeries.coeff k (cycSeries p w) := by
    rw [coeff_cycSeries_lt hk_lt w, mul_inv_cancel_left₀ hfk]
  rw [hmom]
  ring

/-- **Power-Series Criterion for Mod-`p` Projective-Line Compatibility**:
If `u_inf` and `u_slope b` (`b ∈ ZMod p`) have mod-`p` augmentation `0` and for every `k < p`:
1. `∑ b : ZMod p, b ^ j * coeff k (cycSeries p (u_slope b)) = 0` for all `j < p - 1 - k`, and
2. `coeff k (cycSeries p u_inf) + ∑ b : ZMod p, b ^ (p - 1 - k) * coeff k (cycSeries p (u_slope b)) = 0`,
then `(u_inf y : ZMod p) + ∑ b : ZMod p, (u_slope b (x + b * y) : ZMod p) = 0` for all `x, y`. -/
theorem mod_p_line_reconstruction_of_series {p : ℕ} [Fact p.Prime]
    (u_inf : ZMod p → ℤ) (u_slope : ZMod p → ZMod p → ℤ)
    (haug_inf : (cycAug u_inf : ZMod p) = 0)
    (haug_slope : ∀ b : ZMod p, (cycAug (u_slope b) : ZMod p) = 0)
    (hlow : ∀ k < p, ∀ j < p - 1 - k,
      (∑ b : ZMod p, b ^ j * PowerSeries.coeff k (cycSeries p (u_slope b))) = 0)
    (htop : ∀ k < p,
      PowerSeries.coeff k (cycSeries p u_inf) +
        (∑ b : ZMod p, b ^ (p - 1 - k) * PowerSeries.coeff k (cycSeries p (u_slope b))) = 0) :
    ∀ x y : ZMod p,
      (u_inf y : ZMod p) + (∑ b : ZMod p, (u_slope b (x + b * y) : ZMod p)) = 0 := by
  classical
  intro x y
  rw [zmod_point_eq_from_cycSeries u_inf haug_inf y]
  have hslope_pt : ∀ b : ZMod p,
      (u_slope b (x + b * y) : ZMod p) =
        -∑ k ∈ Finset.range p,
          ((k.factorial : ZMod p) * (((p - 1).choose k : ℕ) : ZMod p) *
            (-1 : ZMod p) ^ (p - 1 - k)) *
            PowerSeries.coeff k (cycSeries p (u_slope b)) * (x + b * y) ^ (p - 1 - k) :=
    fun b => zmod_point_eq_from_cycSeries (u_slope b) (haug_slope b) (x + b * y)
  simp_rw [hslope_pt]
  rw [Finset.sum_neg_distrib, ← neg_add, neg_eq_zero, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk_lt : k < p := Finset.mem_range.mp hk
  let ck : ZMod p :=
    (k.factorial : ZMod p) * (((p - 1).choose k : ℕ) : ZMod p) * (-1 : ZMod p) ^ (p - 1 - k)
  change ck * PowerSeries.coeff k (cycSeries p u_inf) * y ^ (p - 1 - k) +
    ∑ b : ZMod p, ck * PowerSeries.coeff k (cycSeries p (u_slope b)) * (x + b * y) ^ (p - 1 - k) = 0
  have hbinom_xy : ∀ b : ZMod p,
      (x + b * y) ^ (p - 1 - k) =
        b ^ (p - 1 - k) * y ^ (p - 1 - k) +
          ∑ j ∈ Finset.range (p - 1 - k),
            b ^ j * (y ^ j * x ^ (p - 1 - k - j) * (((p - 1 - k).choose j : ℕ) : ZMod p)) := by
    intro b
    have hb := add_pow (b * y) x (p - 1 - k)
    rw [add_comm x (b * y), hb, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
      Nat.choose_self, Nat.cast_one, mul_one, mul_pow, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow]
    ring
  simp_rw [hbinom_xy, mul_add]
  rw [Finset.sum_add_distrib]
  have hpart_top : ck * PowerSeries.coeff k (cycSeries p u_inf) * y ^ (p - 1 - k) +
      (∑ b : ZMod p, ck * PowerSeries.coeff k (cycSeries p (u_slope b)) *
        (b ^ (p - 1 - k) * y ^ (p - 1 - k))) = 0 := by
    have hfactor : ck * PowerSeries.coeff k (cycSeries p u_inf) * y ^ (p - 1 - k) +
        (∑ b : ZMod p, ck * PowerSeries.coeff k (cycSeries p (u_slope b)) *
          (b ^ (p - 1 - k) * y ^ (p - 1 - k))) =
        ck * y ^ (p - 1 - k) *
          (PowerSeries.coeff k (cycSeries p u_inf) +
            ∑ b : ZMod p, b ^ (p - 1 - k) * PowerSeries.coeff k (cycSeries p (u_slope b))) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun b _ => by ring
    rw [hfactor, htop k hk_lt, mul_zero]
  have hpart_low : (∑ b : ZMod p, ck * PowerSeries.coeff k (cycSeries p (u_slope b)) *
      ∑ j ∈ Finset.range (p - 1 - k),
        b ^ j * (y ^ j * x ^ (p - 1 - k - j) * (((p - 1 - k).choose j : ℕ) : ZMod p))) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_lt : j < p - 1 - k := Finset.mem_range.mp hj
    have hfactor : (∑ b : ZMod p, ck * PowerSeries.coeff k (cycSeries p (u_slope b)) *
        (b ^ j * (y ^ j * x ^ (p - 1 - k - j) * (((p - 1 - k).choose j : ℕ) : ZMod p)))) =
        (ck * (y ^ j * x ^ (p - 1 - k - j) * (((p - 1 - k).choose j : ℕ) : ZMod p))) *
          ∑ b : ZMod p, b ^ j * PowerSeries.coeff k (cycSeries p (u_slope b)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hfactor, hlow k hk_lt j hj_lt, mul_zero]
  rw [← add_assoc, hpart_top, zero_add, hpart_low]

/-! ## Truncated Monomial Stretch-Rescaling `U ↦ c * T^d` and Auxiliary Polynomial `P(U)` -/

/-- Truncated substitution `U ↦ c * T^d` below degree `p` on `PowerSeries (ZMod p)`. -/
noncomputable def stretchRescale (p d : ℕ) (c : ZMod p)
    (F : PowerSeries (ZMod p)) : PowerSeries (ZMod p) :=
  ∑ m ∈ Finset.range p,
    PowerSeries.C (c ^ m * PowerSeries.coeff m F) * PowerSeries.X ^ (d * m)

theorem coeff_stretchRescale {p d k : ℕ} (hd : 1 ≤ d) (hk : k < p) (c : ZMod p)
    (F : PowerSeries (ZMod p)) :
    PowerSeries.coeff k (stretchRescale p d c F) =
      if d ∣ k then c ^ (k / d) * PowerSeries.coeff (k / d) F else 0 := by
  classical
  unfold stretchRescale
  rw [map_sum]
  by_cases hdvd : d ∣ k
  · simp only [hdvd, ↓reduceIte]
    rw [Finset.sum_eq_single (k / d)]
    · rw [Nat.mul_div_cancel' hdvd, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp
    · intro m _ hm
      have hne : k ≠ d * m := by
        intro heq
        apply hm
        rw [heq, Nat.mul_div_right m (by omega)]
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp [hne]
    · intro hmem
      have hlt : k / d < p := lt_of_le_of_lt (Nat.div_le_self k d) hk
      exact False.elim (hmem (Finset.mem_range.mpr hlt))
  · simp only [hdvd, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hne : k ≠ d * m := fun heq => hdvd ⟨m, heq⟩
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    simp [hne]

private theorem stretchRescale_add (p d : ℕ) (c : ZMod p) (F G : PowerSeries (ZMod p)) :
    stretchRescale p d c (F + G) = stretchRescale p d c F + stretchRescale p d c G := by
  unfold stretchRescale
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_add, mul_add, map_add, add_mul]

private theorem stretchRescale_sub (p d : ℕ) (c : ZMod p) (F G : PowerSeries (ZMod p)) :
    stretchRescale p d c (F - G) = stretchRescale p d c F - stretchRescale p d c G := by
  unfold stretchRescale
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_sub, mul_sub, map_sub, sub_mul]

private theorem stretchRescale_C_mul (p d : ℕ) (c a : ZMod p) (F : PowerSeries (ZMod p)) :
    stretchRescale p d c (PowerSeries.C a * F) =
      PowerSeries.C a * stretchRescale p d c F := by
  unfold stretchRescale
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [PowerSeries.coeff_C_mul, ← mul_assoc, mul_comm (c ^ m) a, mul_assoc, map_mul, mul_assoc]

private theorem stretchRescale_one {p d : ℕ} (hp : 1 ≤ p) (c : ZMod p) :
    stretchRescale p d c 1 = 1 := by
  unfold stretchRescale
  rw [Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_one]
  · intro m _ hm0
    simp [PowerSeries.coeff_one, hm0]
  · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hp))

private theorem eqMod_stretchRescale_mul {p d : ℕ} (hd : 1 ≤ d) (c : ZMod p)
    (F G : PowerSeries (ZMod p)) :
    EqMod p (stretchRescale p d c (F * G))
      (stretchRescale p d c F * stretchRescale p d c G) := by
  classical
  intro k hk
  rw [coeff_stretchRescale hd hk,
    PowerSeries.coeff_mul k (stretchRescale p d c F) (stretchRescale p d c G)]
  by_cases hdvd : d ∣ k
  · simp only [hdvd, ↓reduceIte]
    let m := k / d
    have hdm : d * m = k := Nat.mul_div_cancel' hdvd
    rw [PowerSeries.coeff_mul (k / d) F G, Finset.mul_sum,
      ← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal k) (fun uv => d ∣ uv.1)]
    have hnot : (∑ uv ∈ (Finset.antidiagonal k).filter (fun uv => ¬ d ∣ uv.1),
        PowerSeries.coeff uv.1 (stretchRescale p d c F) *
          PowerSeries.coeff uv.2 (stretchRescale p d c G)) = 0 := by
      refine Finset.sum_eq_zero fun uv huv => ?_
      have hmem := Finset.mem_filter.mp huv
      have huv1_lt : uv.1 < p := by
        have := Finset.mem_antidiagonal.mp hmem.1; omega
      rw [coeff_stretchRescale hd huv1_lt]
      simp [hmem.2]
    rw [hnot, add_zero]
    refine Finset.sum_bij (fun (ab : ℕ × ℕ) _ => (d * ab.1, d * ab.2)) ?_ ?_ ?_ ?_
    · intro ab hab
      rw [Finset.mem_filter, Finset.mem_antidiagonal]
      have hab_sum : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
      exact ⟨by rw [← Nat.mul_add, hab_sum, hdm], ⟨ab.1, rfl⟩⟩
    · intro ab₁ _ ab₂ _ heq
      have h1 := Nat.mul_left_cancel (by omega : 0 < d) (Prod.mk.inj heq).1
      have h2 := Nat.mul_left_cancel (by omega : 0 < d) (Prod.mk.inj heq).2
      exact Prod.ext h1 h2
    · intro uv huv
      have hmem := Finset.mem_filter.mp huv
      have huv_sum : uv.1 + uv.2 = k := Finset.mem_antidiagonal.mp hmem.1
      have hd1 : d ∣ uv.1 := hmem.2
      have hd2 : d ∣ uv.2 := by
        rcases hdvd with ⟨q, hq⟩
        rcases hd1 with ⟨q₁, hq₁⟩
        refine ⟨q - q₁, ?_⟩
        rw [Nat.mul_sub_left_distrib, ← hq, ← hq₁]
        omega
      have hq1 := Nat.mul_div_cancel' hd1
      have hq2 := Nat.mul_div_cancel' hd2
      refine ⟨(uv.1 / d, uv.2 / d), ?_, Prod.ext hq1 hq2⟩
      rw [Finset.mem_antidiagonal]
      apply Nat.mul_left_cancel (by omega : 0 < d)
      rw [Nat.mul_add, hq1, hq2, huv_sum, hdm]
    · intro ab hab
      have hab_sum : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
      have h1_lt : d * ab.1 < p := by
        have : d * ab.1 ≤ d * m := Nat.mul_le_mul_left d (by omega)
        omega
      have h2_lt : d * ab.2 < p := by
        have : d * ab.2 ≤ d * m := Nat.mul_le_mul_left d (by omega)
        omega
      have hd1 : d ∣ d * ab.1 := ⟨ab.1, rfl⟩
      have hd2 : d ∣ d * ab.2 := ⟨ab.2, rfl⟩
      rw [coeff_stretchRescale hd h1_lt, coeff_stretchRescale hd h2_lt]
      simp only [hd1, hd2, ↓reduceIte,
        Nat.mul_div_cancel_left ab.1 (by omega : 0 < d),
        Nat.mul_div_cancel_left ab.2 (by omega : 0 < d)]
      calc
        c ^ (k / d) * (PowerSeries.coeff ab.1 F * PowerSeries.coeff ab.2 G)
          = c ^ (ab.1 + ab.2) * (PowerSeries.coeff ab.1 F * PowerSeries.coeff ab.2 G) := by
              rw [hab_sum]
        _ = (c ^ ab.1 * PowerSeries.coeff ab.1 F) *
              (c ^ ab.2 * PowerSeries.coeff ab.2 G) := by rw [pow_add]; ring
  · simp only [hdvd, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun uv huv => ?_
    have huv_sum : uv.1 + uv.2 = k := Finset.mem_antidiagonal.mp huv
    have h1_lt : uv.1 < p := by omega
    have h2_lt : uv.2 < p := by omega
    by_cases hd1 : d ∣ uv.1
    · have hd2 : ¬ d ∣ uv.2 := fun h2 => hdvd (huv_sum ▸ dvd_add hd1 h2)
      rw [coeff_stretchRescale hd h2_lt]
      simp [hd2]
    · rw [coeff_stretchRescale hd h1_lt]
      simp [hd1]

private theorem eqMod_stretchRescale_pow {p d : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d) (c : ZMod p)
    (F : PowerSeries (ZMod p)) :
    ∀ n : ℕ, EqMod p (stretchRescale p d c (F ^ n)) ((stretchRescale p d c F) ^ n)
  | 0 => by rw [pow_zero, pow_zero, stretchRescale_one hp]; exact eqMod_refl p 1
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact eqMod_trans (eqMod_stretchRescale_mul hd c (F ^ n) F)
      (eqMod_mul (eqMod_stretchRescale_pow hp hd c F n) (eqMod_refl p _))

theorem eqMod_logTrunc_stretchRescale {p d : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d) (c : ZMod p)
    (F : PowerSeries (ZMod p)) :
    EqMod p (logTrunc p (stretchRescale p d c F))
      (stretchRescale p d c (logTrunc p F)) := by
  unfold logTrunc
  have hsum_sr : ∀ (s : Finset ℕ) (g : ℕ → PowerSeries (ZMod p)),
      stretchRescale p d c (∑ m ∈ s, g m) = ∑ m ∈ s, stretchRescale p d c (g m) := by
    classical
    intro s g
    induction s using Finset.induction_on with
    | empty =>
      unfold stretchRescale
      simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, stretchRescale_add, ih, Finset.sum_insert ha]
  rw [hsum_sr]
  intro k hk
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [stretchRescale_C_mul]
  have hpow := eqMod_stretchRescale_pow hp hd c (F - 1) m
  rw [stretchRescale_sub, stretchRescale_one hp] at hpow
  exact (eqMod_C_mul _ (eqMod_symm hpow)) k hk

/-- **Panraksa's Auxiliary Series `P(U) = 1 + U + ∑_{ν ∈ V} α_ν U^ν` (`arXiv:2610.15262v2`, p. 13)**:
For any prime `p ≥ 5` and any subset `V ⊆ Finset.Icc 2 ((p - 3) / 2)`, there exists
`P : PowerSeries (ZMod p)` such that `coeff 0 P = 1`, `coeff 1 P = 1`, `coeff k P = 0` for all
`k ≥ 2` with `k ∉ V`, and `coeff ν (logTrunc p P) = 0` for every `ν ∈ V`. -/
theorem exists_panraksa_aux_series {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (V : Finset ℕ) (hV : ∀ ν ∈ V, 2 ≤ ν ∧ ν ≤ (p - 3) / 2) :
    ∃ P : PowerSeries (ZMod p),
      PowerSeries.coeff 0 P = 1 ∧
      PowerSeries.coeff 1 P = 1 ∧
      (∀ k, 2 ≤ k → k ∉ V → PowerSeries.coeff k P = 0) ∧
      (∀ ν ∈ V, PowerSeries.coeff ν (logTrunc p P) = 0) := by
  classical
  have hp : p.Prime := Fact.out
  have hstep : ∀ d : ℕ, 1 ≤ d → d ≤ (p - 3) / 2 →
      ∃ P : PowerSeries (ZMod p),
        PowerSeries.coeff 0 P = 1 ∧
        PowerSeries.coeff 1 P = 1 ∧
        (∀ k, 2 ≤ k → k ≤ d → k ∉ V → PowerSeries.coeff k P = 0) ∧
        (∀ k, d < k → PowerSeries.coeff k P = 0) ∧
        (∀ ν ∈ V, ν ≤ d → PowerSeries.coeff ν (logTrunc p P) = 0) := by
    intro d hd_lo
    induction d with
    | zero => omega
    | succ d ih =>
      intro hd_hi
      by_cases hd0 : d = 0
      · subst hd0
        refine ⟨1 + PowerSeries.X, ?_, ?_, ?_, ?_, ?_⟩
        · simp
        · simp
        · intro k hk2 hk1; omega
        · intro k hk_gt
          have hk0 : k ≠ 0 := by omega
          have hk1 : k ≠ 1 := by omega
          rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
          simp [hk0, hk1]
        · intro ν hν hν1
          have := (hV ν hν).1; omega
      · obtain ⟨Pd, h0, h1, hnotV, hgt, hlogV⟩ := ih (by omega) (by omega)
        by_cases hmem : (d + 1) ∈ V
        · let α : ZMod p := -PowerSeries.coeff (d + 1) (logTrunc p Pd)
          let Pnext : PowerSeries (ZMod p) :=
            Pd + PowerSeries.C α * PowerSeries.X ^ (d + 1)
          have hcoeff_add : ∀ k, k ≠ d + 1 → PowerSeries.coeff k Pnext = PowerSeries.coeff k Pd := by
            intro k hne
            dsimp only [Pnext]
            rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
            simp [hne]
          refine ⟨Pnext, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hcoeff_add 0 (by omega), h0]
          · rw [hcoeff_add 1 (by omega), h1]
          · intro k hk2 hkle hnot
            have hne : k ≠ d + 1 := fun heq => hnot (heq ▸ hmem)
            rw [hcoeff_add k hne]
            exact hnotV k hk2 (by omega) hnot
          · intro k hk_gt
            rw [hcoeff_add k (by omega)]
            exact hgt k (by omega)
          · intro ν hν hν_le
            have heq_below : EqMod (d + 1) Pnext Pd :=
              fun k hk => hcoeff_add k (by omega)
            by_cases hν_eq : ν = d + 1
            · subst hν_eq
              let Fα : PowerSeries (ZMod p) := 1 + PowerSeries.C α * PowerSeries.X ^ (d + 1)
              have hFα0 : PowerSeries.coeff 0 Fα = 1 := by
                dsimp only [Fα]
                rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
                  PowerSeries.coeff_X_pow]
                simp
              have hprod_mod : EqMod (d + 2) Pnext (Fα * Pd) := by
                intro k hk
                have hexp : Fα * Pd = Pd + PowerSeries.C α * (PowerSeries.X ^ (d + 1) * Pd) := by
                  dsimp only [Fα]; ring
                dsimp only [Pnext]
                rw [hexp, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
                congr 2
                by_cases hkd : k = d + 1
                · subst hkd
                  have hshift : PowerSeries.coeff (d + 1) (PowerSeries.X ^ (d + 1) * Pd) =
                      PowerSeries.coeff 0 Pd := by
                    simpa using PowerSeries.coeff_X_pow_mul Pd (d + 1) 0
                  rw [hshift, h0, PowerSeries.coeff_X_pow]
                  simp
                · have hlt : k < d + 1 := by omega
                  have hkd_ne : k ≠ d + 1 := by omega
                  rw [PowerSeries.coeff_X_pow, PowerSeries.coeff_mul]
                  simp only [hkd_ne, ↓reduceIte]
                  symm
                  refine Finset.sum_eq_zero fun uv huv => ?_
                  have huv1 : uv.1 ≠ d + 1 := by
                    have := Finset.mem_antidiagonal.mp huv; omega
                  rw [PowerSeries.coeff_X_pow]
                  simp [huv1]
              have hlog_step : PowerSeries.coeff (d + 1) (logTrunc p Pnext) =
                  PowerSeries.coeff (d + 1) (logTrunc p Fα) +
                    PowerSeries.coeff (d + 1) (logTrunc p Pd) := by
                have h1_log := (eqMod_logTrunc hprod_mod) (d + 1) (by omega)
                have h2_log := (logTrunc_mul hFα0 h0) (d + 1) (by omega)
                rw [h1_log, h2_log, map_add]
              have hlog_Fα : PowerSeries.coeff (d + 1) (logTrunc p Fα) = α := by
                unfold logTrunc
                have hsub : Fα - 1 = PowerSeries.C α * PowerSeries.X ^ (d + 1) := by
                  dsimp only [Fα]; ring
                rw [hsub, map_sum, Finset.sum_eq_single 1]
                · simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
                · intro m hm hm1
                  have hm_lo : 2 ≤ m := by
                    have := (Finset.mem_Ico.mp hm).1; omega
                  have hexp_gt : d + 1 < (d + 1) * m := by
                    calc
                      d + 1 = (d + 1) * 1 := (Nat.mul_one _).symm
                      _ < (d + 1) * m := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
                  have hne_exp : d + 1 ≠ (d + 1) * m := by omega
                  rw [mul_pow, ← map_pow, ← pow_mul, ← mul_assoc, ← map_mul,
                    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
                  simp [hne_exp]
                · intro hmem
                  exact False.elim (hmem (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
              rw [hlog_step, hlog_Fα]
              dsimp only [α]
              exact neg_add_cancel _
            · have hlt : ν < d + 1 := by omega
              rw [(eqMod_logTrunc heq_below) ν hlt]
              exact hlogV ν hν (by omega)
        · refine ⟨Pd, h0, h1, ?_, ?_, ?_⟩
          · intro k hk2 hkle hnot
            by_cases hkd : k ≤ d
            · exact hnotV k hk2 hkd hnot
            · exact hgt k (by omega)
          · intro k hk_gt; exact hgt k (by omega)
          · intro ν hν hν_le
            have hne : ν ≠ d + 1 := fun heq => hmem (heq ▸ hν)
            exact hlogV ν hν (by omega)
  obtain ⟨P, h0, h1, hnotV, hgt, hlogV⟩ := hstep ((p - 3) / 2) (by omega) le_rfl
  refine ⟨P, h0, h1, ?_, ?_⟩
  · intro k hk2 hnot
    by_cases hle : k ≤ (p - 3) / 2
    · exact hnotV k hk2 hle hnot
    · exact hgt k (by omega)
  · intro ν hν
    exact hlogV ν hν (hV ν hν).2

/-! ## Panraksa's Proposition 4.8: Rank-2 Full Tail and Augmentation-Matched Witness -/

private theorem eqMod_succ_X_mul {R : Type*} [Semiring R] {d : ℕ}
    {A B : PowerSeries R} (h : EqMod d A B) :
    EqMod (d + 1) (PowerSeries.X * A) (PowerSeries.X * B) := by
  intro k hk
  cases k with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    exact h k (by omega)

/-- **Panraksa Proposition 4.8 with Exact Augmentation Control (`arXiv:2610.15262v2`, pp. 12–14)**:
For every prime `p ≥ 7`, every admissible exponent `r` for `bernoulliIrregularIndices p` satisfying
`2 * r + 1 ≤ p - 2`, and every integer `m : ℤ`, there exists `v : ElemAbelianGroup p 2 → ℤ` with
`∑ x, v x = p^2 * m` and `groupDet v = p^{p + 3 + 2 * r} * m`. -/
theorem rank2_witness_and_full_tail_of_admissible {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp7 : 7 ≤ p) {r : ℕ}
    (hadm : IsAdmissibleExponent p (bernoulliIrregularIndices p) r)
    (hr_hi : 2 * r + 1 ≤ p - 2) (m : ℤ) :
    ∃ v : ElemAbelianGroup p 2 → ℤ,
      (∑ x : ElemAbelianGroup p 2, v x = (p : ℤ) ^ 2 * m) ∧
      groupDet v = (p : ℤ) ^ (p + 3 + 2 * r) * m := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  have _ := hr_hi
  have hp_odd : 3 ≤ p := by omega
  have hr_pos : 1 ≤ r := hadm.1
  -- Step 1: Auxiliary series P(U) annihilating irregular multiples r * ν (2 ≤ ν ≤ (p - 3)/2).
  let V : Finset ℕ :=
    (Finset.Icc 2 ((p - 3) / 2)).filter (fun ν => (r * ν) ∈ bernoulliIrregularIndices p)
  have hV_bounds : ∀ ν ∈ V, 2 ≤ ν ∧ ν ≤ (p - 3) / 2 := by
    intro ν hν
    exact Finset.mem_Icc.mp (Finset.mem_filter.mp hν).1
  obtain ⟨P, hP0, hP1, hP_notV, hP_logV⟩ :=
    exists_panraksa_aux_series (p := p) (by omega) V hV_bounds
  -- Step 2: Construct circular-unit factor g_inf for the line at infinity (e_inf = 2r + 1).
  let L_inf : PowerSeries (ZMod p) :=
    -PowerSeries.C (((2 * r + 1 : ℕ) : ZMod p)) * logTrunc p (expDivSeries p)
  have hEdiv0 : PowerSeries.coeff 0 (expDivSeries p) = 1 := coeff_zero_expDivSeries hp_odd
  have hL_inf0 : PowerSeries.coeff 0 L_inf = 0 := by
    dsimp only [L_inf]
    rw [neg_mul, map_neg, PowerSeries.coeff_C_mul, coeff_zero_logTrunc _ hEdiv0, mul_zero, neg_zero]
  have hL_inf_odd : ∀ k, 3 ≤ k → k ≤ p - 2 → Odd k → PowerSeries.coeff k L_inf = 0 := by
    intro k hk3 hkle hodd
    dsimp only [L_inf]
    rw [neg_mul, map_neg, PowerSeries.coeff_C_mul,
      coeff_logTrunc_expDivSeries_odd hp_odd hk3 hkle hodd, mul_zero, neg_zero]
  have hL_inf_irreg : ∀ i ∈ bernoulliIrregularIndices p, PowerSeries.coeff (2 * i) L_inf = 0 := by
    intro i hi
    have hi_b := (mem_bernoulliIrregularIndices_iff.mp hi).1
    have hbmod0 : bernoulliMod p (2 * i) = 0 :=
      (bernoulliMod_even_eq_zero_iff_mem_irregular hp_odd hi_b.1 hi_b.2).mpr hi
    dsimp only [L_inf]
    rw [neg_mul, map_neg, PowerSeries.coeff_C_mul,
      coeff_logTrunc_expDivSeries_even hp_odd hi_b.1 hi_b.2, hbmod0, mul_zero, mul_zero, neg_zero]
  obtain ⟨g_inf, hg_inf_ser, hg_inf_norm⟩ :=
    exists_circular_unit_vec (p := p) hp7 L_inf hL_inf0 hL_inf_odd hL_inf_irreg
  -- Step 3: For each slope b : ZMod p, construct circular-unit factor g_slope b (e_b = 1).
  let Q_slope : ZMod p → PowerSeries (ZMod p) :=
    fun b => stretchRescale p (2 * r) (b ^ (2 * r + 1)) P
  have hQ0 : ∀ b : ZMod p, PowerSeries.coeff 0 (Q_slope b) = 1 := by
    intro b
    dsimp only [Q_slope]
    rw [coeff_stretchRescale (by omega) hp.pos]
    simp [hP0]
  have hexists_g_slope : ∀ b : ZMod p, ∃ gb : ZMod p → ℤ,
      EqMod (p - 1) (cycSeries p gb)
        (-expTrunc p (logTrunc p (Q_slope b) - logTrunc p (expDivSeries p))) ∧
      ∀ {K : Type} [Field K] [CharZero K] {ζ : K}, IsPrimitiveRoot ζ p →
        (∏ c ∈ Finset.univ.erase (0 : ZMod p), cycEval ζ c gb) = 1 := by
    intro b
    let Lb : PowerSeries (ZMod p) := logTrunc p (Q_slope b) - logTrunc p (expDivSeries p)
    have hlogQ_sr := eqMod_logTrunc_stretchRescale hp.pos (by omega : 1 ≤ 2 * r)
      (b ^ (2 * r + 1)) P
    have hLb0 : PowerSeries.coeff 0 Lb = 0 := by
      dsimp only [Lb]
      rw [map_sub, coeff_zero_logTrunc _ (hQ0 b), coeff_zero_logTrunc _ hEdiv0, sub_self]
    have hLb_odd : ∀ k, 3 ≤ k → k ≤ p - 2 → Odd k → PowerSeries.coeff k Lb = 0 := by
      intro k hk3 hkle hodd
      dsimp only [Lb]
      rw [map_sub, coeff_logTrunc_expDivSeries_odd hp_odd hk3 hkle hodd, sub_zero,
        hlogQ_sr k (by omega), coeff_stretchRescale (by omega) (by omega)]
      have hndvd : ¬ (2 * r ∣ k) := by
        rintro ⟨q, hq⟩
        rcases hodd with ⟨j, hj⟩
        have hk_even : k % 2 = 0 := by rw [hq, mul_assoc]; omega
        omega
      simp [hndvd]
    have hLb_irreg : ∀ i ∈ bernoulliIrregularIndices p, PowerSeries.coeff (2 * i) Lb = 0 := by
      intro i hi
      have hi_b := (mem_bernoulliIrregularIndices_iff.mp hi).1
      have hbmod0 : bernoulliMod p (2 * i) = 0 :=
        (bernoulliMod_even_eq_zero_iff_mem_irregular hp_odd hi_b.1 hi_b.2).mpr hi
      dsimp only [Lb]
      rw [map_sub, coeff_logTrunc_expDivSeries_even hp_odd hi_b.1 hi_b.2, hbmod0, mul_zero,
        sub_zero, hlogQ_sr (2 * i) (by omega), coeff_stretchRescale (by omega) (by omega)]
      by_cases hdvd : 2 * r ∣ 2 * i
      · simp only [hdvd, ↓reduceIte]
        have hrdvd : r ∣ i := by
          rcases hdvd with ⟨ν, hν⟩
          rw [mul_assoc] at hν
          exact ⟨ν, Nat.mul_left_cancel (by omega : 0 < 2) hν⟩
        let ν := i / r
        have hrν : r * ν = i := Nat.mul_div_cancel' hrdvd
        have hdiv_eq : (2 * i) / (2 * r) = ν := by
          rw [← hrν, show 2 * (r * ν) = (2 * r) * ν by ring,
            Nat.mul_div_right ν (by omega)]
        rw [hdiv_eq]
        have hν_ne0 : ν ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hrν; omega
        have hν_ne1 : ν ≠ 1 := by
          intro h1
          rw [h1, mul_one] at hrν
          have hadm_i := hadm.2 i hi hrdvd
          rw [← hrν] at hadm_i
          have : p - 1 < 2 * r + 1 :=
            Nat.lt_of_mul_lt_mul_left (by simpa [mul_comm] using hadm_i)
          omega
        have hν_hi : ν ≤ (p - 3) / 2 := by
          have hle : 1 * ν ≤ r * ν := Nat.mul_le_mul_right ν hr_pos
          rw [one_mul, hrν] at hle
          exact le_trans hle hi_b.2
        have hν_lo : 2 ≤ ν := by
          rcases h : ν with _ | _ | n
          · exact False.elim (hν_ne0 h)
          · exact False.elim (hν_ne1 h)
          · omega
        have hν_mem : ν ∈ V :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hν_lo, hν_hi⟩, by rwa [hrν]⟩
        rw [hP_logV ν hν_mem, mul_zero]
      · simp [hdvd]
    obtain ⟨gb, hgb_ser, hgb_norm⟩ :=
      exists_circular_unit_vec (p := p) hp7 Lb hLb0 hLb_odd hLb_irreg
    exact ⟨gb, hgb_ser, fun hζ => hgb_norm hζ⟩
  choose g_slope hg_slope_ser hg_slope_norm using hexists_g_slope
  -- Step 4: Form unshifted line elements u_inf and u_slope b and verify cycSeries congruences.
  let u_inf : ZMod p → ℤ := cycMul (cycPow cycOneSubX (2 * r + 1)) g_inf
  let u_slope : ZMod p → ZMod p → ℤ := fun b => cycMul cycOneSubX (g_slope b)
  have haug_inf_z : cycAug u_inf = 0 := by
    dsimp only [u_inf]
    rw [cycAug_mul, cycAug_pow, cycAug_oneSubX, zero_pow (by omega), zero_mul]
  have haug_slope_z : ∀ b : ZMod p, cycAug (u_slope b) = 0 := by
    intro b
    dsimp only [u_slope]
    rw [cycAug_mul, cycAug_oneSubX, zero_mul]
  have hu_inf_series : EqMod p (cycSeries p u_inf) (PowerSeries.X ^ (2 * r + 1)) := by
    have h1 := eqMod_cycSeries_mul (p := p) (cycPow cycOneSubX (2 * r + 1)) g_inf
    have h2 := eqMod_cycSeries_pow (p := p) cycOneSubX (2 * r + 1)
    rw [cycSeries_oneSubX hp_odd] at h2
    have hodd_neg : (-(PowerSeries.X * expDivSeries p)) ^ (2 * r + 1) =
        -(PowerSeries.X ^ (2 * r + 1) * (expDivSeries p) ^ (2 * r + 1)) := by
      have hodd2r1 : Odd (2 * r + 1) := ⟨r, rfl⟩
      rw [neg_eq_neg_one_mul, mul_pow, hodd2r1.neg_one_pow, mul_pow, neg_one_mul]
    rw [hodd_neg] at h2
    have hcancel_ediv : EqMod (p - 1)
        ((expDivSeries p) ^ (2 * r + 1) * expTrunc p L_inf) 1 := by
      have hEpow0 : PowerSeries.coeff 0 ((expDivSeries p) ^ (2 * r + 1)) = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
          ← PowerSeries.coeff_zero_eq_constantCoeff, hEdiv0, one_pow]
      have hlp : EqMod p (logTrunc p ((expDivSeries p) ^ (2 * r + 1))) (-L_inf) := by
        have h := logTrunc_pow hEdiv0 (2 * r + 1)
        intro k hk
        rw [h k hk]
        dsimp only [L_inf]
        rw [neg_mul, neg_neg]
      have hexp_ediv : EqMod p ((expDivSeries p) ^ (2 * r + 1)) (expTrunc p (-L_inf)) :=
        eqMod_trans (eqMod_symm (expTrunc_logTrunc hEpow0)) (eqMod_expTrunc hlp)
      have hsum_zero : -L_inf + L_inf = 0 := neg_add_cancel L_inf
      have hexp0 : expTrunc p (0 : PowerSeries (ZMod p)) = 1 := by
        unfold expTrunc
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.pos)]
        have hr0 : ∑ j ∈ (Finset.range p).erase 0,
            PowerSeries.C (((j.factorial : ZMod p))⁻¹) * (0 : PowerSeries (ZMod p)) ^ j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [zero_pow (Finset.mem_erase.mp hj).1, mul_zero]
        rw [hr0, add_zero]; simp
      have hprod1 : EqMod p (expTrunc p (-L_inf) * expTrunc p L_inf) 1 := by
        have hadd := eqMod_symm (expTrunc_add (by rw [map_neg, hL_inf0, neg_zero]) hL_inf0)
        rwa [hsum_zero, hexp0] at hadd
      exact eqMod_mono (by omega)
        (eqMod_trans (eqMod_mul hexp_ediv (eqMod_refl p _)) hprod1)
    have hg_prod : EqMod (p - 1)
        ((expDivSeries p) ^ (2 * r + 1) * cycSeries p g_inf) (-1) := by
      have hm := eqMod_mul (eqMod_refl (p - 1) ((expDivSeries p) ^ (2 * r + 1))) hg_inf_ser
      have hneg_r : (expDivSeries p) ^ (2 * r + 1) * (-expTrunc p L_inf) =
          -((expDivSeries p) ^ (2 * r + 1) * expTrunc p L_inf) := by ring
      rw [hneg_r] at hm
      exact eqMod_trans hm (eqMod_neg hcancel_ediv)
    have hX_lift : EqMod p
        (PowerSeries.X ^ (2 * r + 1) * ((expDivSeries p) ^ (2 * r + 1) * cycSeries p g_inf))
        (PowerSeries.X ^ (2 * r + 1) * (-1)) := by
      have hsplitX : PowerSeries.X ^ (2 * r + 1) =
          (PowerSeries.X : PowerSeries (ZMod p)) ^ (2 * r) * PowerSeries.X := pow_succ _ _
      rw [hsplitX, mul_assoc, mul_assoc]
      refine eqMod_mul (eqMod_refl p _) ?_
      have hup := eqMod_succ_X_mul hg_prod
      rwa [Nat.sub_add_cancel hp.pos] at hup
    refine eqMod_trans h1 (eqMod_trans (eqMod_mul h2 (eqMod_refl p _)) ?_)
    have hrew1 : -(PowerSeries.X ^ (2 * r + 1) * (expDivSeries p) ^ (2 * r + 1)) *
        cycSeries p g_inf =
        -(PowerSeries.X ^ (2 * r + 1) *
          ((expDivSeries p) ^ (2 * r + 1) * cycSeries p g_inf)) := by ring
    have hrew2 : -(PowerSeries.X ^ (2 * r + 1) * (-1 : PowerSeries (ZMod p))) =
        PowerSeries.X ^ (2 * r + 1) := by ring
    rw [hrew1]
    conv_rhs => rw [← hrew2]
    exact eqMod_neg hX_lift
  have hu_slope_series : ∀ b : ZMod p,
      EqMod p (cycSeries p (u_slope b)) (PowerSeries.X * Q_slope b) := by
    intro b
    have h1 := eqMod_cycSeries_mul (p := p) cycOneSubX (g_slope b)
    rw [cycSeries_oneSubX hp_odd] at h1
    let Lb : PowerSeries (ZMod p) := logTrunc p (Q_slope b) - logTrunc p (expDivSeries p)
    have hLb0 : PowerSeries.coeff 0 Lb = 0 := by
      dsimp only [Lb]
      rw [map_sub, coeff_zero_logTrunc _ (hQ0 b), coeff_zero_logTrunc _ hEdiv0, sub_self]
    have hEd_Q : EqMod (p - 1) (expDivSeries p * expTrunc p Lb) (Q_slope b) := by
      have hexpE := eqMod_symm (expTrunc_logTrunc hEdiv0)
      have hexpQ := expTrunc_logTrunc (hQ0 b)
      have hadd := eqMod_symm (expTrunc_add (coeff_zero_logTrunc _ hEdiv0) hLb0)
      have hsum_eq : logTrunc p (expDivSeries p) + Lb = logTrunc p (Q_slope b) := by
        dsimp only [Lb]; ring
      rw [hsum_eq] at hadd
      exact eqMod_mono (by omega)
        (eqMod_trans (eqMod_mul hexpE (eqMod_refl p _)) (eqMod_trans hadd hexpQ))
    have hg_prod : EqMod (p - 1) (expDivSeries p * cycSeries p (g_slope b)) (-Q_slope b) := by
      have hm := eqMod_mul (eqMod_refl (p - 1) (expDivSeries p)) (hg_slope_ser b)
      have hneg_r : expDivSeries p * (-expTrunc p Lb) = -(expDivSeries p * expTrunc p Lb) := by
        ring
      rw [hneg_r] at hm
      exact eqMod_trans hm (eqMod_neg hEd_Q)
    have hX_lift : EqMod p
        (PowerSeries.X * (expDivSeries p * cycSeries p (g_slope b)))
        (PowerSeries.X * (-Q_slope b)) := by
      have hup := eqMod_succ_X_mul hg_prod
      rwa [Nat.sub_add_cancel hp.pos] at hup
    refine eqMod_trans h1 ?_
    have hrew1 : -(PowerSeries.X * expDivSeries p) * cycSeries p (g_slope b) =
        -(PowerSeries.X * (expDivSeries p * cycSeries p (g_slope b))) := by ring
    have hrew2 : -(PowerSeries.X * (-Q_slope b)) = PowerSeries.X * Q_slope b := by ring
    rw [hrew1, ← hrew2]
    exact eqMod_neg hX_lift
  -- Step 5: Verify the two power-sum compatibility conditions for all k < p.
  have hmod_compat : ∀ x y : ZMod p,
      (u_inf y : ZMod p) + (∑ b : ZMod p, (u_slope b (x + b * y) : ZMod p)) = 0 := by
    apply mod_p_line_reconstruction_of_series u_inf u_slope
      (by rw [haug_inf_z]; simp) (fun b => by rw [haug_slope_z b]; simp)
    · intro k hk j hj
      have hslope_k : ∀ b : ZMod p,
          PowerSeries.coeff k (cycSeries p (u_slope b)) =
            PowerSeries.coeff k (PowerSeries.X * Q_slope b) :=
        fun b => hu_slope_series b k hk
      simp_rw [hslope_k]
      cases k with
      | zero =>
        simp
      | succ k' =>
        simp_rw [PowerSeries.coeff_succ_X_mul]
        have hk'_lt : k' < p := by omega
        by_cases hdvd : 2 * r ∣ k'
        · let ν := k' / (2 * r)
          have hk'_eq : 2 * r * ν = k' := Nat.mul_div_cancel' hdvd
          have hcoeff_Q : ∀ b : ZMod p,
              PowerSeries.coeff k' (Q_slope b) =
                b ^ ((2 * r + 1) * ν) * PowerSeries.coeff ν P := by
            intro b
            dsimp only [Q_slope]
            rw [coeff_stretchRescale (by omega) hk'_lt]
            simp only [hdvd, ↓reduceIte, ← pow_mul]
            rfl
          simp_rw [hcoeff_Q]
          have hfactor : (∑ b : ZMod p, b ^ j * (b ^ ((2 * r + 1) * ν) * PowerSeries.coeff ν P)) =
              PowerSeries.coeff ν P * ∑ b : ZMod p, b ^ (j + (2 * r + 1) * ν) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by rw [pow_add]; ring
          rw [hfactor]
          rcases Nat.eq_zero_or_pos ν with hν0 | hν_pos
          · rw [hν0]
            simp only [Nat.mul_zero, Nat.add_zero]
            rw [zmod_sum_pow_lt (by omega), mul_zero]
          · by_cases hν1 : ν = 1
            · rw [hν1] at hk'_eq ⊢
              simp only [Nat.mul_one] at hk'_eq ⊢
              rw [zmod_sum_pow_lt (by omega), mul_zero]
            · have hν2 : 2 ≤ ν := by omega
              by_cases hνV : ν ∈ V
              · have hν_irreg : (r * ν) ∈ bernoulliIrregularIndices p :=
                  (Finset.mem_filter.mp hνV).2
                have hadm_ν := hadm.2 (r * ν) hν_irreg ⟨ν, rfl⟩
                have hgt_p1 : p - 1 < (2 * r + 1) * ν := by
                  have hmul : r * (p - 1) < r * ((2 * r + 1) * ν) := by
                    calc
                      r * (p - 1) < (2 * r + 1) * (r * ν) := hadm_ν
                      _ = r * ((2 * r + 1) * ν) := by ring
                  exact Nat.lt_of_mul_lt_mul_left hmul
                let dν := (2 * r + 1) * ν - (p - 1)
                have hdν_pos : 1 ≤ dν := by dsimp only [dν]; omega
                have hν_le : ν ≤ (p - 3) / 2 := (hV_bounds ν hνV).2
                have hdν_lt : dν < k' + 1 := by
                  have hexp_ν : (2 * r + 1) * ν = 2 * r * ν + ν := by ring
                  dsimp only [dν]
                  rw [hexp_ν, hk'_eq]
                  omega
                have hb_red : ∀ b : ZMod p,
                    b ^ (j + (2 * r + 1) * ν) = b ^ (j + dν) := by
                  intro b
                  by_cases hb0 : b = 0
                  · subst hb0
                    rw [zero_pow (by omega), zero_pow (by omega)]
                  · have hsplit_e : j + (2 * r + 1) * ν = (p - 1) + (j + dν) := by
                      dsimp only [dν]; omega
                    rw [hsplit_e, pow_add, ZMod.pow_card_sub_one_eq_one hb0, one_mul]
                simp_rw [hb_red]
                rw [zmod_sum_pow_lt (by omega), mul_zero]
              · rw [hP_notV ν hν2 hνV, zero_mul]
        · have hQ_zero : ∀ b : ZMod p, PowerSeries.coeff k' (Q_slope b) = 0 := by
            intro b
            dsimp only [Q_slope]
            rw [coeff_stretchRescale (by omega) hk'_lt]; simp [hdvd]
          simp_rw [hQ_zero, mul_zero]
          exact Finset.sum_const_zero
    · intro k hk
      rw [hu_inf_series k hk]
      have hslope_k : ∀ b : ZMod p,
          PowerSeries.coeff k (cycSeries p (u_slope b)) =
            PowerSeries.coeff k (PowerSeries.X * Q_slope b) :=
        fun b => hu_slope_series b k hk
      simp_rw [hslope_k]
      cases k with
      | zero =>
        rw [PowerSeries.coeff_X_pow]
        simp
      | succ k' =>
        simp_rw [PowerSeries.coeff_succ_X_mul]
        have hk'_lt : k' < p := by omega
        by_cases hdvd : 2 * r ∣ k'
        · let ν := k' / (2 * r)
          have hk'_eq : 2 * r * ν = k' := Nat.mul_div_cancel' hdvd
          have hcoeff_Q : ∀ b : ZMod p,
              PowerSeries.coeff k' (Q_slope b) =
                b ^ ((2 * r + 1) * ν) * PowerSeries.coeff ν P := by
            intro b
            dsimp only [Q_slope]
            rw [coeff_stretchRescale (by omega) hk'_lt]
            simp only [hdvd, ↓reduceIte, ← pow_mul]
            rfl
          simp_rw [hcoeff_Q]
          have hfactor : (∑ b : ZMod p,
              b ^ (p - 1 - (k' + 1)) * (b ^ ((2 * r + 1) * ν) * PowerSeries.coeff ν P)) =
              PowerSeries.coeff ν P *
                ∑ b : ZMod p, b ^ (p - 1 - (k' + 1) + (2 * r + 1) * ν) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by rw [pow_add]; ring
          rw [hfactor]
          rcases Nat.eq_zero_or_pos ν with hν0 | hν_pos
          · have hk'0 : k' = 0 := by rw [hν0, Nat.mul_zero] at hk'_eq; omega
            subst hk'0
            rw [hν0, PowerSeries.coeff_X_pow]
            have hne1 : 1 ≠ 2 * r + 1 := by omega
            simp only [hne1, ↓reduceIte, Nat.mul_zero, Nat.add_zero, zero_add]
            rw [zmod_sum_pow_lt (by omega), mul_zero]
          · by_cases hν1 : ν = 1
            · have hk'_2r : k' = 2 * r := by rw [hν1, Nat.mul_one] at hk'_eq; exact hk'_eq.symm
              subst hk'_2r
              rw [hν1, PowerSeries.coeff_X_pow]
              simp only [↓reduceIte, hP1, one_mul]
              rw [show p - 1 - (2 * r + 1) + (2 * r + 1) * 1 = p - 1 by omega,
                zmod_sum_pow_sub_one, add_neg_cancel]
            · have hν2 : 2 ≤ ν := by dsimp only [ν] at hν_pos hν1 ⊢; omega
              have hgt_2r : 2 * r < k' := by
                rw [← hk'_eq]
                calc
                  2 * r = 2 * r * 1 := (Nat.mul_one _).symm
                  _ < 2 * r * ν := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
              have hk_ne : k' + 1 ≠ 2 * r + 1 := by omega
              rw [PowerSeries.coeff_X_pow]
              simp only [hk_ne, ↓reduceIte, zero_add]
              by_cases hνV : ν ∈ V
              · have hν_irreg : (r * ν) ∈ bernoulliIrregularIndices p :=
                  (Finset.mem_filter.mp hνV).2
                have hadm_ν := hadm.2 (r * ν) hν_irreg ⟨ν, rfl⟩
                have hgt_p1 : p - 1 < (2 * r + 1) * ν := by
                  have hmul : r * (p - 1) < r * ((2 * r + 1) * ν) := by
                    calc
                      r * (p - 1) < (2 * r + 1) * (r * ν) := hadm_ν
                      _ = r * ((2 * r + 1) * ν) := by ring
                  exact Nat.lt_of_mul_lt_mul_left hmul
                let dν := (2 * r + 1) * ν - (p - 1)
                have hdν_pos : 1 ≤ dν := by dsimp only [dν]; omega
                have hν_le : ν ≤ (p - 3) / 2 := (hV_bounds ν hνV).2
                have hdν_lt : dν < k' + 1 := by
                  have hexp_ν : (2 * r + 1) * ν = 2 * r * ν + ν := by ring
                  dsimp only [dν]
                  rw [hexp_ν, hk'_eq]
                  omega
                have hb_red : ∀ b : ZMod p,
                    b ^ (p - 1 - (k' + 1) + (2 * r + 1) * ν) =
                      b ^ (p - 1 - (k' + 1) + dν) := by
                  intro b
                  by_cases hb0 : b = 0
                  · subst hb0
                    rw [zero_pow (by omega), zero_pow (by omega)]
                  · have hsplit_e : p - 1 - (k' + 1) + (2 * r + 1) * ν =
                        (p - 1) + (p - 1 - (k' + 1) + dν) := by
                      dsimp only [dν]; omega
                    rw [hsplit_e, pow_add, ZMod.pow_card_sub_one_eq_one hb0, one_mul]
                simp_rw [hb_red]
                rw [zmod_sum_pow_lt (by omega), mul_zero]
              · rw [hP_notV ν hν2 hνV, zero_mul]
        · have hk_ne : k' + 1 ≠ 2 * r + 1 := by
            intro heq; apply hdvd; exact ⟨1, by omega⟩
          rw [PowerSeries.coeff_X_pow]
          simp only [hk_ne, ↓reduceIte, zero_add]
          have hQ_zero : ∀ b : ZMod p, PowerSeries.coeff k' (Q_slope b) = 0 := by
            intro b
            dsimp only [Q_slope]
            rw [coeff_stretchRescale (by omega) hk'_lt]; simp [hdvd]
          simp_rw [hQ_zero, mul_zero]
          exact Finset.sum_const_zero
  -- Step 6: Shift every line projection by + p * m, reconstruct on ZMod p × ZMod p, and evaluate det.
  let s : ℤ := (p : ℤ) ^ 2 * m
  let π_inf : ZMod p → ℤ := fun t => u_inf t + (p : ℤ) * m
  let π_slope : ZMod p → ZMod p → ℤ := fun b t => u_slope b t + (p : ℤ) * m
  have hsum_inf : ∑ t : ZMod p, π_inf t = s := by
    dsimp only [π_inf, s]
    rw [Finset.sum_add_distrib, show (∑ t : ZMod p, u_inf t) = cycAug u_inf from rfl,
      haug_inf_z, zero_add, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have hsum_slope : ∀ b : ZMod p, ∑ t : ZMod p, π_slope b t = s := by
    intro b
    dsimp only [π_slope, s]
    rw [Finset.sum_add_distrib, show (∑ t : ZMod p, u_slope b t) = cycAug (u_slope b) from rfl,
      haug_slope_z b, zero_add, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have hmod_π : ∀ x y : ZMod p,
      (π_inf y : ZMod p) + (∑ b : ZMod p, (π_slope b (x + b * y) : ZMod p)) - (s : ZMod p) = 0 := by
    intro x y
    have h1 : (π_inf y : ZMod p) = (u_inf y : ZMod p) := by simp [π_inf]
    have h2 : ∀ b : ZMod p, (π_slope b (x + b * y) : ZMod p) = (u_slope b (x + b * y) : ZMod p) :=
      fun b => by simp [π_slope]
    have h3 : (s : ZMod p) = 0 := by simp [s]
    rw [h1, Finset.sum_congr rfl (fun b _ => h2 b), h3, sub_zero]
    exact hmod_compat x y
  let v_prod : ZMod p × ZMod p → ℤ := reconstructRank2Vec s π_inf π_slope
  obtain ⟨hsum_v, hproj_inf, hproj_slope⟩ :=
    reconstructRank2Vec_spec s π_inf π_slope hsum_inf hsum_slope hmod_π
  have hdet_prod : groupDet v_prod = (p : ℤ) ^ (p + 3 + 2 * r) * m := by
    let K := (Polynomial.cyclotomic p ℚ).SplittingField
    obtain ⟨ζ, hζ⟩ := exists_charZero_primitiveRoot_pos p hp.pos
    have hcast_det := groupDet_zmod_prod_eq_line_norms (K := K) hp hζ v_prod
    have hshift_eval : ∀ (u : ZMod p → ℤ) (c : ZMod p), c ≠ 0 →
        (∑ t : ZMod p, ((u t + (p : ℤ) * m : ℤ) : K) * ζ ^ (c * t).val) = cycEval ζ c u := by
      intro u c hc0
      have hzero_sum : (∑ t : ZMod p, ζ ^ (c * t).val) = 0 := by
        let ec : ZMod p ≃ ZMod p :=
          { toFun := fun t => c * t
            invFun := fun t => c⁻¹ * t
            left_inv := fun t => inv_mul_cancel_left₀ hc0 t
            right_inv := fun t => mul_inv_cancel_left₀ hc0 t }
        have hbij := Fintype.sum_equiv ec
          (fun t => ζ ^ (c * t).val) (fun z => ζ ^ z.val) (fun _ => rfl)
        rw [hbij]
        exact sum_zmod_pow_primitiveRoot_eq_zero hp.one_lt hζ
      simp_rw [Int.cast_add, add_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hzero_sum, mul_zero, add_zero]
      rfl
    have hprod_inf : (∏ c ∈ Finset.univ.erase (0 : ZMod p),
        ∑ y : ZMod p, (lineProjInf v_prod y : K) * ζ ^ (c * y).val) = (p : K) ^ (2 * r + 1) := by
      have hterm : ∀ c ∈ Finset.univ.erase (0 : ZMod p),
          (∑ y : ZMod p, (lineProjInf v_prod y : K) * ζ ^ (c * y).val) =
            (1 - ζ ^ c.val) ^ (2 * r + 1) * cycEval ζ c g_inf := by
        intro c hc
        dsimp only [v_prod]
        simp_rw [hproj_inf]
        rw [hshift_eval u_inf c (Finset.mem_erase.mp hc).1]
        dsimp only [u_inf]
        rw [cycEval_mul hζ.pow_eq_one, cycEval_pow hζ.pow_eq_one, cycEval_oneSubX]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow,
        prod_zmod_one_sub_pow_isPrimitiveRoot hζ, hg_inf_norm hζ, mul_one]
    have hprod_slope : (∏ b : ZMod p, ∏ c ∈ Finset.univ.erase (0 : ZMod p),
        ∑ t : ZMod p, (lineProjSlope v_prod b t : K) * ζ ^ (c * t).val) = (p : K) ^ p := by
      have hper_b : ∀ b : ZMod p,
          (∏ c ∈ Finset.univ.erase (0 : ZMod p),
            ∑ t : ZMod p, (lineProjSlope v_prod b t : K) * ζ ^ (c * t).val) = (p : K) := by
        intro b
        have hterm : ∀ c ∈ Finset.univ.erase (0 : ZMod p),
            (∑ t : ZMod p, (lineProjSlope v_prod b t : K) * ζ ^ (c * t).val) =
              (1 - ζ ^ c.val) * cycEval ζ c (g_slope b) := by
          intro c hc
          dsimp only [v_prod]
          simp_rw [hproj_slope b]
          rw [hshift_eval (u_slope b) c (Finset.mem_erase.mp hc).1]
          dsimp only [u_slope]
          rw [cycEval_mul hζ.pow_eq_one, cycEval_oneSubX]
        rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib,
          prod_zmod_one_sub_pow_isPrimitiveRoot hζ, hg_slope_norm b hζ, mul_one]
      simp_rw [hper_b]
      rw [Finset.prod_const, Finset.card_univ, ZMod.card]
    dsimp only [v_prod] at hcast_det
    rw [hsum_v, hprod_inf, hprod_slope] at hcast_det
    have hrhs : (s : K) * (p : K) ^ (2 * r + 1) * (p : K) ^ p =
        (((p : ℤ) ^ (p + 3 + 2 * r) * m : ℤ) : K) := by
      have hz : s * (p : ℤ) ^ (2 * r + 1) * (p : ℤ) ^ p =
          (p : ℤ) ^ (p + 3 + 2 * r) * m := by
        dsimp only [s]
        rw [show p + 3 + 2 * r = 2 + (2 * r + 1) + p by omega, pow_add, pow_add]
        ring
      let f : ℤ →+* K := Int.castRingHom K
      have hf : f (s * (p : ℤ) ^ (2 * r + 1) * (p : ℤ) ^ p) =
          (s : K) * (p : K) ^ (2 * r + 1) * (p : K) ^ p := by
        rw [map_mul, map_mul, map_pow, map_pow]
        rfl
      rw [← hf, hz]
      rfl
    rw [hrhs] at hcast_det
    exact Int.cast_injective hcast_det
  let e := elemAbelianRank2AddEquiv p
  refine ⟨v_prod ∘ e, ?_, ?_⟩
  · have hsum_e : ∑ x : ElemAbelianGroup p 2, (v_prod ∘ e) x =
        ∑ u : ZMod p × ZMod p, v_prod u :=
      Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)
    rw [hsum_e, hsum_v]
  · rw [(show groupDet (v_prod ∘ e) = groupDet v_prod from
      det_circulant_comp_addEquiv e v_prod), hdet_prod]

/-! ## Unconditional Bound `2 * r_p + 1 ≤ p - 2` and Rank-2 Witnesses for All Primes `p ≥ 7` -/

private theorem bernoulli_four_eq : _root_.bernoulli 4 = -1 / 30 := by
  have h5 := sum_choose_mul_bernoulli 5
  have h3_zero : _root_.bernoulli 3 = 0 :=
    _root_.bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h5_zero : _root_.bernoulli 5 = 0 :=
    _root_.bernoulli_eq_zero_of_odd (by decide) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h5
  have hc0 : (5 : ℕ).choose 0 = 1 := by decide
  have hc1 : (5 : ℕ).choose 1 = 5 := by decide
  have hc2 : (5 : ℕ).choose 2 = 10 := by decide
  have hc3 : (5 : ℕ).choose 3 = 10 := by decide
  have hc4 : (5 : ℕ).choose 4 = 5 := by decide
  have hc5 : (5 : ℕ).choose 5 = 1 := by decide
  rw [hc0, hc1, hc2, hc3, hc4, hc5, _root_.bernoulli_zero, _root_.bernoulli_one,
    _root_.bernoulli_two, h3_zero, h5_zero] at h5
  norm_num at h5
  linarith

private theorem bernoulliIrregularIndices_seven_eq_empty :
    bernoulliIrregularIndices 7 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  obtain ⟨⟨h1, h2⟩, hdvd⟩ := mem_bernoulliIrregularIndices_iff.mp hi
  have hi_cases : i = 1 ∨ i = 2 := by omega
  rcases hi_cases with rfl | rfl
  · rw [show 2 * 1 = 2 from rfl, _root_.bernoulli_two] at hdvd
    norm_num at hdvd
  · rw [show 2 * 2 = 4 from rfl, bernoulli_four_eq] at hdvd
    norm_num at hdvd

/-- For every prime `p ≥ 7`, the Bernoulli admissibility threshold satisfies
`2 * admissibleThreshold p (bernoulliIrregularIndices p) + 1 ≤ p - 2`. -/
theorem admissibleThreshold_bernoulli_two_mul_add_one_le {p : ℕ}
    (hp : p.Prime) (hp7 : 7 ≤ p) :
    2 * admissibleThreshold p (bernoulliIrregularIndices p) + 1 ≤ p - 2 := by
  by_cases hp11 : 11 ≤ p
  · have hraabe := bernoulli_admissible_threshold_le_raabe hp hp11
    omega
  · have hp_eq7 : p = 7 := by
      by_contra hne
      have hcases : p = 8 ∨ p = 9 ∨ p = 10 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact (by decide : ¬ Nat.Prime 8) hp
      · exact (by decide : ¬ Nat.Prime 9) hp
      · exact (by decide : ¬ Nat.Prime 10) hp
    subst hp_eq7
    rw [bernoulliIrregularIndices_seven_eq_empty]
    have h1 : admissibleThreshold 7 ∅ ≤ 1 :=
      admissibleThreshold_le_of_admissible (by simp) ⟨le_rfl, by simp⟩
    omega

/-- **Unconditional Augmentation-Matched `C_p × C_p` Witness Theorem (`p ≥ 7`)**:
For every prime `p ≥ 7`, there exists `v : ElemAbelianGroup p 2 → ℤ` with
`∑ x, v x = |C_p^2| = p^2` and `groupDet v = p^{p + 3 + 2 r_p}`. -/
theorem exists_rank2_augmentation_matched_witness_ge_7 {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp7 : 7 ≤ p) :
    ∃ v : ElemAbelianGroup p 2 → ℤ,
      (∑ x : ElemAbelianGroup p 2, v x = (Fintype.card (ElemAbelianGroup p 2) : ℤ)) ∧
      groupDet v = (p : ℤ) ^ (p + 3 + 2 * admissibleThreshold p (bernoulliIrregularIndices p)) := by
  have hI : ∀ i ∈ bernoulliIrregularIndices p, 1 ≤ i ∧ i ≤ (p - 3) / 2 :=
    fun _ hi => (mem_bernoulliIrregularIndices_iff.mp hi).1
  obtain ⟨v, hsum, hdet⟩ := rank2_witness_and_full_tail_of_admissible hp hp7
    (admissibleThreshold_spec hI)
    (admissibleThreshold_bernoulli_two_mul_add_one_le hp hp7) 1
  refine ⟨v, ?_, by simpa using hdet⟩
  rw [hsum, mul_one, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ZMod.card, Nat.cast_pow]

end TruthMines.VandiverBernoulliGroupDeterminants
