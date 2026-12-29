module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve.ZetaAddition
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Algebra.BigOperators.Field

/-!
# The Tate coordinate point map and its exact group law

Coefficient comparison along a geometric sequence proves the cubic equation,
the chord/tangent formulas, and the multiplicative parameter group law with
kernel the integral powers of the Tate period.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial WeierstrassCurve
open scoped BigOperators

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

/-! ### 4.1B Calculus-Free `t`-Taylor Coefficient Extraction, Pointwise Cubic Equation, and Group Homomorphism -/

section TateTaylorAndGroupLaw

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
/-- **Ultrametric Polynomial-Plus-Remainder Coefficient Vanishing Lemma**:
If `0 < ‖q‖ < 1` and `∑_{j ≤ d} c_j (q^k)^j + R(q^k) = 0` with `‖R(q^k)‖ ≤ M ‖q^k‖^{d+1}` for all
sufficiently large `k : ℕ`, then `c_j = 0` for every `j ≤ d`. -/
theorem ultrametric_poly_coeff_zero {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (d : ℕ) (c : ℕ → K) (R : K → K) (M : ℝ)
    (heq : ∀ᶠ k : ℕ in atTop,
      (∑ j ∈ Finset.range (d + 1), c j * (q ^ k) ^ j) + R (q ^ k) = 0)
    (hrem : ∀ᶠ k : ℕ in atTop, ‖R (q ^ k)‖ ≤ M * ‖q ^ k‖ ^ (d + 1)) :
    ∀ j ≤ d, c j = 0 := by
  have hq_ne0 : q ≠ 0 := norm_pos_iff.mp hq0
  induction d generalizing c R M with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    have hlim : Tendsto (fun k : ℕ ↦ -R (q ^ k)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun k : ℕ ↦ M * ‖q‖ ^ k) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).const_mul M
      refine squeeze_zero_norm' ?_ hpow
      filter_upwards [hrem] with k hk
      simpa only [norm_neg, zero_add, pow_one, norm_pow] using hk
    have hconst : Tendsto (fun _ : ℕ ↦ c 0) atTop (𝓝 0) := by
      refine hlim.congr' ?_
      filter_upwards [heq] with k hk
      rw [Finset.sum_range_one] at hk
      simp only [pow_zero, mul_one] at hk
      linear_combination -hk
    exact tendsto_nhds_unique tendsto_const_nhds hconst
  | succ d ih =>
    have hc0 : c 0 = 0 := by
      let R₀ : K → K := fun t ↦ (∑ j ∈ Finset.range (d + 1), c (j + 1) * t ^ (j + 1)) + R t
      have hlim : Tendsto (fun k : ℕ ↦ -R₀ (q ^ k)) atTop (𝓝 0) := by
        have hsum_lim : Tendsto
            (fun k : ℕ ↦ ∑ j ∈ Finset.range (d + 1), c (j + 1) * (q ^ k) ^ (j + 1))
            atTop (𝓝 0) := by
          rw [show (0 : K) = ∑ _j ∈ Finset.range (d + 1), (0 : K) by simp]
          refine tendsto_finsetSum (Finset.range (d + 1)) fun j _ ↦ ?_
          have hp : Tendsto (fun k : ℕ ↦ (q ^ (j + 1)) ^ k) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_norm_lt_one
              (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega))
          have hmul : Tendsto (fun k : ℕ ↦ c (j + 1) * (q ^ (j + 1)) ^ k) atTop (𝓝 0) := by
            simpa only [mul_zero] using hp.const_mul (c (j + 1))
          refine hmul.congr fun k ↦ ?_
          rw [← pow_mul, mul_comm (j + 1) k, pow_mul]
        have hR_lim : Tendsto (fun k : ℕ ↦ R (q ^ k)) atTop (𝓝 0) := by
          have hpow : Tendsto (fun k : ℕ ↦ M * (‖q‖ ^ (d + 2)) ^ k) atTop (𝓝 0) := by
            simpa only [mul_zero] using
              (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg (norm_nonneg q) _)
                (pow_lt_one₀ (norm_nonneg q) hq1 (by omega))).const_mul M
          refine squeeze_zero_norm' ?_ hpow
          filter_upwards [hrem] with k hk
          calc ‖R (q ^ k)‖ ≤ M * ‖q ^ k‖ ^ (d + 1 + 1) := hk
            _ = M * (‖q‖ ^ (d + 2)) ^ k := by
                rw [norm_pow, ← pow_mul, mul_comm k (d + 1 + 1), pow_mul]
        simpa only [R₀, neg_zero, add_zero] using (hsum_lim.add hR_lim).neg
      have hconst : Tendsto (fun _ : ℕ ↦ c 0) atTop (𝓝 0) := by
        refine hlim.congr' ?_
        filter_upwards [heq] with k hk
        rw [Finset.sum_range_succ'] at hk
        simp only [pow_zero, mul_one] at hk
        dsimp only [R₀]
        linear_combination -hk
      exact tendsto_nhds_unique tendsto_const_nhds hconst
    have hrest : ∀ j ≤ d, c (j + 1) = 0 := by
      refine ih (fun j ↦ c (j + 1)) (fun t ↦ R t / t) M ?_ ?_
      · filter_upwards [heq] with k hk
        have hqk0 : q ^ k ≠ 0 := pow_ne_zero k hq_ne0
        rw [Finset.sum_range_succ', hc0, zero_mul, add_zero] at hk
        have hdiv : ((∑ j ∈ Finset.range (d + 1), c (j + 1) * (q ^ k) ^ (j + 1)) + R (q ^ k)) /
            (q ^ k) = 0 := by rw [hk, zero_div]
        rw [add_div, Finset.sum_div] at hdiv
        refine Eq.trans ?_ hdiv
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hqk0]
      · filter_upwards [hrem] with k hk
        have hqk_pos : 0 < ‖q ^ k‖ := by rw [norm_pow]; exact pow_pos hq0 k
        rw [norm_div]
        apply (div_le_iff₀ hqk_pos).mpr
        simpa only [pow_succ, mul_assoc] using hk
    intro j hj
    rcases j with _ | j
    · exact hc0
    · exact hrest j (by omega)

omit [CharZero K] in
/-- Double geometric-Lambert rearrangement (`Fubini` on `ℕ × ℕ` in ultrametric `K`):
if `F(v) = ∑_{m ≥ 1} P(m) v^m` for all `‖v‖ < 1` (with `P : ℕ → ℤ`), then for `‖q‖ < 1`,
`∑_{n ≥ 1} F(q^n) = lambertSeries P q`. -/
theorem tsum_powerSeries_eq_lambertSeries {P : ℕ → ℤ} {F : K → K}
    (hF : ∀ {v : K}, ‖v‖ < 1 → HasSum (fun m : ℕ ↦ (P (m + 1) : K) * v ^ (m + 1)) (F v))
    {q : K} (hq1 : ‖q‖ < 1) :
    (∑' n : ℕ, F (q ^ (n + 1))) = lambertSeries P q := by
  have hgeom : ∀ {v : K}, ‖v‖ < 1 → HasSum (fun n : ℕ ↦ v ^ (n + 1)) (tateZetaKernel v) := by
    intro v hv
    have hv1 : (1 : K) - v ≠ 0 := by
      intro h0
      have hn := norm_one_sub_eq_one_of_lt_one hv
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have hrem : Tendsto (fun N : ℕ ↦ tateZetaKernel v - v ^ (N + 1) / (1 - v))
          atTop (𝓝 (tateZetaKernel v)) := by
        have h0 : Tendsto (fun N : ℕ ↦ v ^ (N + 1) / (1 - v)) atTop (𝓝 0) := by
          refine squeeze_zero_norm (fun N ↦ ?_)
            ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg v) hv).comp
              (tendsto_add_atTop_nat 1))
          dsimp only [Function.comp_def]
          rw [norm_div, norm_one_sub_eq_one_of_lt_one hv, div_one, norm_pow]
        simpa only [sub_zero] using (tendsto_const_nhds (x := tateZetaKernel v)).sub h0
      refine hrem.congr fun N ↦ ?_
      have hid := tateZetaKernel_sub_poly_eq hv1 N
      unfold tateZetaKernelPoly at hid
      linear_combination hid
    · refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg v) hv).comp_injective
          (fun _ _ h ↦ Nat.succ.inj h))
      rw [norm_pow]; rfl
  let gProd : ℕ → ℕ → K := fun n m ↦ (P (m + 1) : K) * q ^ ((n + 1) * (m + 1))
  have hsum_prod : Summable (Function.uncurry gProd) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).eventually
        (gt_mem_nhds hε))
    rw [Filter.eventually_cofinite]
    refine ((Finset.range (L + 1) ×ˢ Finset.range (L + 1)).finite_toSet).subset ?_
    intro ⟨n, m⟩ hnm
    have hnm' : ε ≤ dist (gProd n m) 0 := not_lt.mp hnm
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    by_contra hnot
    have hge : L + 1 ≤ (n + 1) * (m + 1) := by
      by_cases hn : n < L + 1
      · have hm : L + 1 ≤ m := not_lt.mp fun hm' ↦ hnot ⟨hn, hm'⟩
        calc L + 1 ≤ m + 1 := by omega
          _ ≤ (n + 1) * (m + 1) := Nat.le_mul_of_pos_left _ (by omega)
      · have hn' : L + 1 ≤ n := not_lt.mp hn
        calc L + 1 ≤ n + 1 := by omega
          _ ≤ (n + 1) * (m + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hbound : ‖gProd n m‖ ≤ ‖q‖ ^ (L + 1) := by
      dsimp only [gProd]
      rw [norm_mul, norm_pow]
      calc ‖(P (m + 1) : K)‖ * ‖q‖ ^ ((n + 1) * (m + 1))
          ≤ 1 * ‖q‖ ^ (L + 1) := mul_le_mul (IsUltrametricDist.norm_intCast_le_one K _)
            (pow_le_pow_of_le_one (norm_nonneg q) hq1.le hge)
            (pow_nonneg (norm_nonneg q) _) zero_le_one
        _ = ‖q‖ ^ (L + 1) := one_mul _
    rw [dist_zero_right] at hnm'
    exact not_lt_of_ge (hnm'.trans hbound) (hL (L + 1) (by omega))
  have hcomm : (∑' n : ℕ, ∑' m : ℕ, gProd n m) = ∑' m : ℕ, ∑' n : ℕ, gProd n m :=
    (Summable.tsum_comm (f := gProd) hsum_prod).symm
  have hlhs : (∑' n : ℕ, ∑' m : ℕ, gProd n m) = ∑' n : ℕ, F (q ^ (n + 1)) := by
    refine tsum_congr fun n ↦ ?_
    have hqn : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    have hs := (hF hqn).tsum_eq
    rw [← hs]
    refine tsum_congr fun m ↦ ?_
    dsimp only [gProd]
    rw [← pow_mul]
  have hrhs : (∑' m : ℕ, ∑' n : ℕ, gProd n m) = lambertSeries P q := by
    unfold lambertSeries
    have hs_lam : Summable (fun m : ℕ ↦ lambertTerm P q (m + 1)) :=
      (summable_lambertTerm P hq1).comp_injective (fun _ _ h ↦ Nat.succ.inj h)
    rw [tsum_eq_zero_add' hs_lam]
    have h0 : lambertTerm P q 0 = 0 := lambertTerm_zero P q
    rw [h0, zero_add]
    refine tsum_congr fun m ↦ ?_
    have hqm : ‖q ^ (m + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    have hgs := ((hgeom hqm).mul_left (P (m + 1) : K)).tsum_eq
    have heq_inner : (∑' n : ℕ, gProd n m) =
        ∑' n : ℕ, (P (m + 1) : K) * (q ^ (m + 1)) ^ (n + 1) := by
      refine tsum_congr fun n ↦ ?_
      dsimp only [gProd]
      rw [← pow_mul, mul_comm (m + 1) (n + 1)]
    rw [heq_inner, hgs]
    simp [lambertTerm, tateZetaKernel, mul_div_assoc]
  rw [← hlhs, hcomm, hrhs]

/-- Weight-three Eulerian generating function `∑_{m ≥ 1} m³ v^m`.
The weight-one case is the existing `tateXKernel`. -/
def eulerianRat3 (v : K) : K :=
  v * (v ^ 2 + 4 * v + 1) / (1 - v) ^ 4

/-- Weight-five Eulerian generating function `∑_{m ≥ 1} m⁵ v^m`. -/
def eulerianRat5 (v : K) : K :=
  v * (v ^ 4 + 26 * v ^ 3 + 66 * v ^ 2 + 26 * v + 1) / (1 - v) ^ 6

/-- Numerator of the shifted weight-one Eulerian series remainder. -/
def eulerianRemPoly1 (M : ℕ) (v : K) : K :=
  ((-(M : ℤ)) : K) * v + ((M + 1 : ℤ) : K)

/-- Numerator of the shifted weight-three Eulerian series remainder. -/
def eulerianRemPoly3 (M : ℕ) (v : K) : K :=
  let m : ℤ := M
  ((-m ^ 3 : ℤ) : K) * v ^ 3 +
    ((3 * m ^ 3 + 3 * m ^ 2 - 3 * m + 1 : ℤ) : K) * v ^ 2 +
    ((-3 * m ^ 3 - 6 * m ^ 2 + 4 : ℤ) : K) * v +
    ((m ^ 3 + 3 * m ^ 2 + 3 * m + 1 : ℤ) : K)

/-- Numerator of the shifted weight-five Eulerian series remainder. -/
def eulerianRemPoly5 (M : ℕ) (v : K) : K :=
  let m : ℤ := M
  ((-m ^ 5 : ℤ) : K) * v ^ 5 +
    ((5 * m ^ 5 + 5 * m ^ 4 - 10 * m ^ 3 + 10 * m ^ 2 - 5 * m + 1 : ℤ) : K) * v ^ 4 +
    ((-10 * m ^ 5 - 20 * m ^ 4 + 20 * m ^ 3 + 20 * m ^ 2 - 50 * m + 26 : ℤ) : K) * v ^ 3 +
    ((10 * m ^ 5 + 30 * m ^ 4 - 60 * m ^ 2 + 66 : ℤ) : K) * v ^ 2 +
    ((-5 * m ^ 5 - 20 * m ^ 4 - 20 * m ^ 3 + 20 * m ^ 2 + 50 * m + 26 : ℤ) : K) * v +
    ((m ^ 5 + 5 * m ^ 4 + 10 * m ^ 3 + 10 * m ^ 2 + 5 * m + 1 : ℤ) : K)

omit [CharZero K] in
theorem tsum_eulerianRat_eq_tateS {r : ℕ} {E : K → K} {Q : ℕ → K → K}
    (hQ_norm : ∀ (M : ℕ) {v : K}, ‖v‖ < 1 → ‖Q M v‖ ≤ 1)
    (hQ0 : ∀ v : K, E v = v * Q 0 v / (1 - v) ^ (r + 1))
    (hQ_step : ∀ (M : ℕ) (v : K),
      Q M v - v * Q (M + 1) v = (((M + 1 : ℕ) : K) ^ r) * (1 - v) ^ (r + 1))
    {q : K} (hq1 : ‖q‖ < 1) :
    (∑' n : ℕ, E (q ^ (n + 1))) = tateS r q := by
  refine tsum_powerSeries_eq_lambertSeries (P := fun n : ℕ ↦ (n : ℤ) ^ r) (fun {v} hv ↦ ?_) hq1
  have hv1 : (1 : K) - v ≠ 0 := by
    intro h0
    have hn := norm_one_sub_eq_one_of_lt_one hv
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have hden : ((1 : K) - v) ^ (r + 1) ≠ 0 := pow_ne_zero _ hv1
  have hQ_id : ∀ M : ℕ,
      (∑ m ∈ Finset.range M, (((m + 1 : ℕ) : K) ^ r) * v ^ (m + 1)) =
        E v - v ^ (M + 1) * Q M v / (1 - v) ^ (r + 1) := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_one, hQ0 v, sub_self]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have hmul : v ^ (M + 1) * (Q M v - v * Q (M + 1) v) =
          ((((M + 1 : ℕ) : K) ^ r) * v ^ (M + 1)) * (1 - v) ^ (r + 1) := by
        rw [hQ_step M v]; ring
      have hdiv : (v ^ (M + 1) * Q M v - v ^ (M + 1 + 1) * Q (M + 1) v) / (1 - v) ^ (r + 1) =
          (((M + 1 : ℕ) : K) ^ r) * v ^ (M + 1) := by
        have heq_num : v ^ (M + 1) * Q M v - v ^ (M + 1 + 1) * Q (M + 1) v =
            v ^ (M + 1) * (Q M v - v * Q (M + 1) v) := by rw [pow_succ]; ring
        rw [heq_num, hmul, mul_div_cancel_right₀ _ hden]
      rw [sub_div] at hdiv
      linear_combination -hdiv
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · have h0 : Tendsto (fun M : ℕ ↦ v ^ (M + 1) * Q M v / (1 - v) ^ (r + 1)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun M ↦ ?_)
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg v) hv).comp
          (tendsto_add_atTop_nat 1))
      dsimp only [Function.comp_def]
      rw [norm_div, norm_pow, norm_one_sub_eq_one_of_lt_one hv, one_pow, div_one,
        norm_mul, norm_pow]
      calc ‖v‖ ^ (M + 1) * ‖Q M v‖ ≤ ‖v‖ ^ (M + 1) * 1 :=
            mul_le_mul_of_nonneg_left (hQ_norm M hv) (pow_nonneg (norm_nonneg v) _)
        _ = ‖v‖ ^ (M + 1) := mul_one _
    have hlim : Tendsto (fun M : ℕ ↦ E v - v ^ (M + 1) * Q M v / (1 - v) ^ (r + 1))
        atTop (𝓝 (E v)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := E v)).sub h0
    refine hlim.congr fun M ↦ ?_
    simpa only [Int.cast_pow, Int.cast_natCast] using (hQ_id M).symm
  · refine Summable.of_nonneg_of_le (fun m ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg v) hv).comp_injective
        (fun _ _ h ↦ Nat.succ.inj h))
    dsimp only [Function.comp_def]
    rw [norm_mul, norm_pow]
    have hle1 : ‖(((m + 1 : ℕ) : K) ^ r)‖ ≤ 1 := by
      rw [← Nat.cast_pow]
      exact IsUltrametricDist.norm_natCast_le_one K _
    simpa only [Int.cast_pow, Int.cast_natCast, one_mul] using
      mul_le_mul hle1 le_rfl (pow_nonneg (norm_nonneg v) _) zero_le_one

omit [CompleteSpace K] [CharZero K] in
theorem norm_intCast_mul_pow_le_one (c : ℤ) {v : K} (hv : ‖v‖ < 1) (k : ℕ) :
    ‖(c : K) * v ^ k‖ ≤ 1 := by
  rw [norm_mul, norm_pow]
  calc ‖(c : K)‖ * ‖v‖ ^ k ≤ 1 * 1 :=
        mul_le_mul (IsUltrametricDist.norm_intCast_le_one K c)
          (pow_le_one₀ (norm_nonneg v) hv.le) (pow_nonneg (norm_nonneg v) k) zero_le_one
    _ = 1 := one_mul 1

omit [CharZero K] in
theorem tsum_eulerianRat1_eq_tateS1 {q : K} (hq1 : ‖q‖ < 1) :
    (∑' n : ℕ, tateXKernel (q ^ (n + 1))) = tateS 1 q :=
  tsum_eulerianRat_eq_tateS (Q := eulerianRemPoly1)
    (fun M {v} hv ↦ by
      unfold eulerianRemPoly1
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · simpa only [Int.cast_neg, Int.cast_natCast, pow_one] using
          norm_intCast_mul_pow_le_one (-(M : ℤ)) hv 1
      · exact IsUltrametricDist.norm_intCast_le_one K _)
    (fun v ↦ by unfold tateXKernel eulerianRemPoly1; push_cast; congr 1; ring)
    (fun M v ↦ by unfold eulerianRemPoly1; push_cast; ring) hq1

omit [CharZero K] in
theorem tsum_eulerianRat3_eq_tateS3 {q : K} (hq1 : ‖q‖ < 1) :
    (∑' n : ℕ, eulerianRat3 (q ^ (n + 1))) = tateS 3 q :=
  tsum_eulerianRat_eq_tateS (Q := eulerianRemPoly3)
    (fun M {v} hv ↦ by
      unfold eulerianRemPoly3
      dsimp only
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
        (IsUltrametricDist.norm_intCast_le_one K _))
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
        (by simpa only [pow_one] using
          norm_intCast_mul_pow_le_one (-3 * (M : ℤ) ^ 3 - 6 * (M : ℤ) ^ 2 + 4) hv 1))
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (norm_intCast_mul_pow_le_one (-(M : ℤ) ^ 3) hv 3)
          (norm_intCast_mul_pow_le_one (3 * (M : ℤ) ^ 3 + 3 * (M : ℤ) ^ 2 - 3 * (M : ℤ) + 1) hv 2)))
    (fun v ↦ by unfold eulerianRat3 eulerianRemPoly3; dsimp only; push_cast; congr 1; ring)
    (fun M v ↦ by unfold eulerianRemPoly3; dsimp only; push_cast; ring) hq1

omit [CharZero K] in
theorem tsum_eulerianRat5_eq_tateS5 {q : K} (hq1 : ‖q‖ < 1) :
    (∑' n : ℕ, eulerianRat5 (q ^ (n + 1))) = tateS 5 q :=
  tsum_eulerianRat_eq_tateS (Q := eulerianRemPoly5)
    (fun M {v} hv ↦ by
      unfold eulerianRemPoly5
      dsimp only
      let m : ℤ := M
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
        (IsUltrametricDist.norm_intCast_le_one K _))
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
        (by simpa only [pow_one] using
          norm_intCast_mul_pow_le_one (-5 * m ^ 5 - 20 * m ^ 4 - 20 * m ^ 3 + 20 * m ^ 2 + 50 * m + 26) hv 1))
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
        (norm_intCast_mul_pow_le_one (10 * m ^ 5 + 30 * m ^ 4 - 60 * m ^ 2 + 66) hv 2))
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
        (norm_intCast_mul_pow_le_one (-10 * m ^ 5 - 20 * m ^ 4 + 20 * m ^ 3 + 20 * m ^ 2 - 50 * m + 26) hv 3))
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (norm_intCast_mul_pow_le_one (-m ^ 5) hv 5)
          (norm_intCast_mul_pow_le_one (5 * m ^ 5 + 5 * m ^ 4 - 10 * m ^ 3 + 10 * m ^ 2 - 5 * m + 1) hv 4)))
    (fun v ↦ by unfold eulerianRat5 eulerianRemPoly5; dsimp only; push_cast; congr 1; ring)
    (fun M v ↦ by unfold eulerianRemPoly5; dsimp only; push_cast; ring) hq1

/-- Positive-branch Taylor basis `c_k(w) = w^k (w + 1)` for `g(z(1 + t))`. -/
def tateLiePos (k : ℕ) (w : K) : K :=
  w ^ k * (w + 1)

/-- Negative-branch Taylor basis `cn_k(w) = (-1)^{k-1} w (w + 1)^k` for `-g(z / (1 + t))`. -/
def tateLieNeg (k : ℕ) (w : K) : K :=
  (-1 : K) ^ (k - 1) * w * (w + 1) ^ k

/-- Positive-branch Taylor basis `d_k(w) = (k + 1) c_{k+1}(w) + k c_k(w)` for `f_X(z(1 + t))`. -/
def tateXLiePos (k : ℕ) (w : K) : K :=
  ((k + 1 : ℕ) : K) * tateLiePos (k + 1) w + ((k : ℕ) : K) * tateLiePos k w

/-- Negative-branch Taylor basis `dn_k(w) = (k + 1) cn_{k+1}(w) + k cn_k(w)` for `f_X(z / (1 + t))`. -/
def tateXLieNeg (k : ℕ) (w : K) : K :=
  ((k + 1 : ℕ) : K) * tateLieNeg (k + 1) w + ((k : ℕ) : K) * tateLieNeg k w

/-- Bilateral `k`-th Taylor coefficient `C_k(u, q)` of `tateZeta (u * (1 + t)) q` around `t = 0`. -/
def tateC (k : ℕ) (u q : K) : K :=
  tateLiePos k (tateZetaKernel u) +
    ∑' n : ℕ,
      (tateLiePos k (tateZetaKernel (q ^ (n + 1) * u)) +
        tateLieNeg k (tateZetaKernel (q ^ (n + 1) * u⁻¹)))

/-- Bilateral `k`-th Taylor coefficient `D_k(u, q) = (k + 1) C_{k+1}(u, q) + k C_k(u, q)`
of `tateShortX (u * (1 + t)) q` around `t = 0`. -/
def tateD (k : ℕ) (u q : K) : K :=
  ((k + 1 : ℕ) : K) * tateC (k + 1) u q + ((k : ℕ) : K) * tateC k u q

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateZetaKernel_mul_one_add_eq {z t : K} (hz1 : (1 : K) - z ≠ 0)
    (hwt : (1 : K) - tateZetaKernel z * t ≠ 0) :
    tateZetaKernel (z * (1 + t)) =
      tateZetaKernel z * (1 + t) / (1 - tateZetaKernel z * t) := by
  have hrel : (1 : K) - tateZetaKernel z * t = (1 - z * (1 + t)) / (1 - z) := by
    unfold tateZetaKernel
    rw [div_mul_eq_mul_div, one_sub_div hz1]
    congr 1
    ring
  have hzt : (1 : K) - z * (1 + t) ≠ 0 := by
    intro h0; apply hwt; rw [hrel, h0, zero_div]
  change z * (1 + t) / (1 - z * (1 + t)) =
    tateZetaKernel z * (1 + t) / (1 - tateZetaKernel z * t)
  rw [div_eq_div_iff hzt hwt, hrel]
  unfold tateZetaKernel
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem neg_tateZetaKernel_div_one_add_eq {z t : K} (hz1 : (1 : K) - z ≠ 0)
    (ht1 : (1 : K) + t ≠ 0) (hwt : (1 : K) + (tateZetaKernel z + 1) * t ≠ 0) :
    -tateZetaKernel (z * (1 + t)⁻¹) =
      -tateZetaKernel z / (1 + (tateZetaKernel z + 1) * t) := by
  have hrel : (1 : K) + (tateZetaKernel z + 1) * t =
      ((1 + t) - z) / (1 - z) := by
    unfold tateZetaKernel
    rw [div_add_one hz1, div_mul_eq_mul_div, one_add_div hz1]
    congr 1
    ring
  have hzt_sub : (1 : K) + t - z ≠ 0 := by
    intro h0; apply hwt; rw [hrel, h0, zero_div]
  have h2 : (1 : K) - z * (1 + t)⁻¹ = (1 + t - z) / (1 + t) := by
    rw [eq_div_iff ht1, sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ ht1, mul_one]
  have hzt : (1 : K) - z * (1 + t)⁻¹ ≠ 0 := by
    rw [h2]; exact div_ne_zero hzt_sub ht1
  change -(z * (1 + t)⁻¹ / (1 - z * (1 + t)⁻¹)) =
    -tateZetaKernel z / (1 + (tateZetaKernel z + 1) * t)
  rw [← neg_div, div_eq_div_iff hzt hwt, hrel, h2]
  unfold tateZetaKernel
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateXKernel_eq_zeta_mul_add_one {z : K} (hz1 : (1 : K) - z ≠ 0) :
    tateXKernel z = tateZetaKernel z * (tateZetaKernel z + 1) := by
  unfold tateXKernel tateZetaKernel
  field_simp [hz1]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateXKernel_mul_one_add_eq {z t : K} (hz1 : (1 : K) - z ≠ 0)
    (hwt : (1 : K) - tateZetaKernel z * t ≠ 0) :
    tateXKernel (z * (1 + t)) =
      tateZetaKernel z * (tateZetaKernel z + 1) * (1 + t) / (1 - tateZetaKernel z * t) ^ 2 := by
  have hzt : (1 : K) - z * (1 + t) ≠ 0 := by
    intro h0; apply hwt
    have hrel : (1 : K) - tateZetaKernel z * t = (1 - z * (1 + t)) / (1 - z) := by
      unfold tateZetaKernel
      rw [div_mul_eq_mul_div, one_sub_div hz1]
      congr 1
      ring
    rw [hrel, h0, zero_div]
  rw [tateXKernel_eq_zeta_mul_add_one hzt, tateZetaKernel_mul_one_add_eq hz1 hwt]
  field_simp [hwt]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateXKernel_div_one_add_eq {z t : K} (hz1 : (1 : K) - z ≠ 0)
    (ht1 : (1 : K) + t ≠ 0) (hwt : (1 : K) + (tateZetaKernel z + 1) * t ≠ 0) :
    tateXKernel (z * (1 + t)⁻¹) =
      tateZetaKernel z * (tateZetaKernel z + 1) * (1 + t) /
        (1 + (tateZetaKernel z + 1) * t) ^ 2 := by
  have hzt : (1 : K) - z * (1 + t)⁻¹ ≠ 0 := by
    intro h0; apply hwt
    have hrel : (1 : K) + (tateZetaKernel z + 1) * t =
        (1 + t) * (1 - z * (1 + t)⁻¹) / (1 - z) := by
      unfold tateZetaKernel; field_simp [hz1, ht1]; ring
    rw [hrel, h0, mul_zero, zero_div]
  have hg : tateZetaKernel (z * (1 + t)⁻¹) =
      tateZetaKernel z / (1 + (tateZetaKernel z + 1) * t) := by
    have hn := neg_tateZetaKernel_div_one_add_eq (t := t) hz1 ht1 hwt
    linear_combination -hn
  rw [tateXKernel_eq_zeta_mul_add_one hzt, hg]
  field_simp [hwt]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateLiePos_taylor5 {w t : K} (hwt : (1 : K) - w * t ≠ 0) :
    w * (1 + t) / (1 - w * t) -
        (w + tateLiePos 1 w * t + tateLiePos 2 w * t ^ 2 + tateLiePos 3 w * t ^ 3 +
          tateLiePos 4 w * t ^ 4 + tateLiePos 5 w * t ^ 5) =
      t ^ 6 * w ^ 6 * (w + 1) / (1 - w * t) := by
  rw [div_sub' hwt]
  congr 1
  unfold tateLiePos
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateLieNeg_taylor5 {w t : K} (hwt : (1 : K) + (w + 1) * t ≠ 0) :
    -w / (1 + (w + 1) * t) -
        (-w + tateLieNeg 1 w * t + tateLieNeg 2 w * t ^ 2 + tateLieNeg 3 w * t ^ 3 +
          tateLieNeg 4 w * t ^ 4 + tateLieNeg 5 w * t ^ 5) =
      -t ^ 6 * w * (w + 1) ^ 6 / (1 + (w + 1) * t) := by
  rw [div_sub' hwt]
  congr 1
  unfold tateLieNeg
  norm_num
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateXLiePos_taylor4 {w t : K} (hwt : (1 : K) - w * t ≠ 0) :
    w * (w + 1) * (1 + t) / (1 - w * t) ^ 2 -
        (w * (w + 1) + tateXLiePos 1 w * t + tateXLiePos 2 w * t ^ 2 +
          tateXLiePos 3 w * t ^ 3 + tateXLiePos 4 w * t ^ 4) =
      -t ^ 5 * w ^ 5 * (w + 1) * (5 * t * w ^ 2 + 4 * t * w - 6 * w - 5) / (1 - w * t) ^ 2 := by
  have hwt2 : ((1 : K) - w * t) ^ 2 ≠ 0 := pow_ne_zero 2 hwt
  rw [div_sub' hwt2]
  congr 1
  unfold tateXLiePos tateLiePos
  push_cast
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateXLieNeg_taylor4 {w t : K} (hwt : (1 : K) + (w + 1) * t ≠ 0) :
    w * (w + 1) * (1 + t) / (1 + (w + 1) * t) ^ 2 -
        (w * (w + 1) + tateXLieNeg 1 w * t + tateXLieNeg 2 w * t ^ 2 +
          tateXLieNeg 3 w * t ^ 3 + tateXLieNeg 4 w * t ^ 4) =
      -t ^ 5 * w * (w + 1) ^ 5 * (5 * t * w ^ 2 + 6 * t * w + t + 6 * w + 1) /
        (1 + (w + 1) * t) ^ 2 := by
  have hwt2 : ((1 : K) + (w + 1) * t) ^ 2 ≠ 0 := pow_ne_zero 2 hwt
  rw [div_sub' hwt2]
  congr 1
  unfold tateXLieNeg tateLieNeg
  push_cast
  norm_num
  ring

omit [CompleteSpace K] [CharZero K] in
theorem norm_tateLiePos_le {w : K} {B : ℝ} (hB1 : 1 ≤ B) (hw : ‖w‖ ≤ B) (k : ℕ) (hk : 1 ≤ k) :
    ‖tateLiePos k w‖ ≤ ‖w‖ * B ^ k := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hw1 : ‖w + 1‖ ≤ B :=
    (IsUltrametricDist.norm_add_le_max w 1).trans (max_le hw (by simpa only [norm_one] using hB1))
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  unfold tateLiePos
  rw [pow_succ', mul_assoc, norm_mul, norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
  calc ‖w‖ ^ m * ‖w + 1‖ ≤ B ^ m * B :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hw m) hw1 (norm_nonneg _) (pow_nonneg hB0 m)
    _ = B ^ (m + 1) := by rw [pow_succ]

omit [CompleteSpace K] [CharZero K] in
theorem norm_tateLieNeg_le {w : K} {B : ℝ} (hB1 : 1 ≤ B) (hw : ‖w‖ ≤ B) (k : ℕ) :
    ‖tateLieNeg k w‖ ≤ ‖w‖ * B ^ k := by
  have hw1 : ‖w + 1‖ ≤ B :=
    (IsUltrametricDist.norm_add_le_max w 1).trans (max_le hw (by simpa only [norm_one] using hB1))
  unfold tateLieNeg
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw1 k) (norm_nonneg w)

omit [CharZero K] in
theorem summable_tateLiePos_shift {q : K} (hq1 : ‖q‖ < 1) (u : K) {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun n : ℕ ↦ tateLiePos k (tateZetaKernel (q ^ (n + 1) * u))) := by
  obtain ⟨_, C, hC1, hb⟩ := eventually_norm_tateZetaKernel_shift_le (w := u) hq1
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  have hpow : Tendsto (fun n : ℕ ↦ (C * C ^ k) * ‖q‖ ^ (n + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp
        (tendsto_add_atTop_nat 1)).const_mul (C * C ^ k)
  refine squeeze_zero_norm (fun n ↦ ?_) hpow
  have hwn : ‖tateZetaKernel (q ^ (n + 1) * u)‖ ≤ C * ‖q‖ ^ (n + 1) := (hb (n + 1) (by omega)).1
  have hwnC : ‖tateZetaKernel (q ^ (n + 1) * u)‖ ≤ C :=
    hwn.trans (mul_le_of_le_one_right (zero_le_one.trans hC1)
      (pow_le_one₀ (norm_nonneg q) hq1.le))
  calc ‖tateLiePos k (tateZetaKernel (q ^ (n + 1) * u))‖
      ≤ ‖tateZetaKernel (q ^ (n + 1) * u)‖ * C ^ k := norm_tateLiePos_le hC1 hwnC k hk
    _ ≤ (C * ‖q‖ ^ (n + 1)) * C ^ k :=
        mul_le_mul_of_nonneg_right hwn (pow_nonneg (zero_le_one.trans hC1) k)
    _ = (C * C ^ k) * ‖q‖ ^ (n + 1) := by ring

omit [CharZero K] in
theorem summable_tateLieNeg_shift {q : K} (hq1 : ‖q‖ < 1) (u : K) (k : ℕ) :
    Summable (fun n : ℕ ↦ tateLieNeg k (tateZetaKernel (q ^ (n + 1) * u⁻¹))) := by
  obtain ⟨_, C, hC1, hb⟩ := eventually_norm_tateZetaKernel_shift_le (w := u⁻¹) hq1
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  have hpow : Tendsto (fun n : ℕ ↦ (C * C ^ k) * ‖q‖ ^ (n + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp
        (tendsto_add_atTop_nat 1)).const_mul (C * C ^ k)
  refine squeeze_zero_norm (fun n ↦ ?_) hpow
  have hwn : ‖tateZetaKernel (q ^ (n + 1) * u⁻¹)‖ ≤ C * ‖q‖ ^ (n + 1) := (hb (n + 1) (by omega)).1
  have hwnC : ‖tateZetaKernel (q ^ (n + 1) * u⁻¹)‖ ≤ C :=
    hwn.trans (mul_le_of_le_one_right (zero_le_one.trans hC1)
      (pow_le_one₀ (norm_nonneg q) hq1.le))
  calc ‖tateLieNeg k (tateZetaKernel (q ^ (n + 1) * u⁻¹))‖
      ≤ ‖tateZetaKernel (q ^ (n + 1) * u⁻¹)‖ * C ^ k := norm_tateLieNeg_le hC1 hwnC k
    _ ≤ (C * ‖q‖ ^ (n + 1)) * C ^ k :=
        mul_le_mul_of_nonneg_right hwn (pow_nonneg (zero_le_one.trans hC1) k)
    _ = (C * C ^ k) * ‖q‖ ^ (n + 1) := by ring

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateC_one_eq {u q : K} (hu0 : u ≠ 0) (hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1) :
    tateC 1 u q = tateShortX u q + 2 * tateS 1 q - 1 / 12 := by
  have hpos : ∀ k : ℕ, (1 : K) - q ^ k * u ≠ 0 := fun k ↦
    sub_ne_zero.mpr (Ne.symm (by simpa only [zpow_natCast] using hu_not_pow k))
  have hneg : ∀ k : ℕ, (1 : K) - q ^ k * u⁻¹ ≠ 0 := fun k hk ↦ by
    apply hu_not_pow (- (k : ℤ))
    rw [zpow_neg, zpow_natCast]
    have h1 : q ^ k = u := (mul_inv_eq_one₀ hu0).mp (sub_eq_zero.mp hk).symm
    rw [h1, inv_mul_cancel₀ hu0]
  unfold tateC tateShortX
  rw [tateX_eq_series]
  have hlead : tateLiePos 1 (tateZetaKernel u) = tateXKernel u := by
    rw [tateXKernel_eq_zeta_mul_add_one (by simpa using hpos 0)]
    unfold tateLiePos; ring
  have hterm : ∀ n : ℕ,
      tateLiePos 1 (tateZetaKernel (q ^ (n + 1) * u)) +
        tateLieNeg 1 (tateZetaKernel (q ^ (n + 1) * u⁻¹)) =
      tateXKernel (q ^ (n + 1) * u) + tateXKernel (q ^ (n + 1) * u⁻¹) := by
    intro n
    rw [tateXKernel_eq_zeta_mul_add_one (hpos (n + 1)),
      tateXKernel_eq_zeta_mul_add_one (hneg (n + 1))]
    unfold tateLiePos tateLieNeg
    norm_num
  simp_rw [hlead, hterm]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateC_two_eq {u q : K} (hu0 : u ≠ 0) (hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1) :
    tateC 2 u q = tateShortY u q - tateShortX u q / 2 + 1 / 24 - tateS 1 q := by
  have hpos : ∀ k : ℕ, (1 : K) - q ^ k * u ≠ 0 := fun k ↦
    sub_ne_zero.mpr (Ne.symm (by simpa only [zpow_natCast] using hu_not_pow k))
  have hneg : ∀ k : ℕ, (1 : K) - q ^ k * u⁻¹ ≠ 0 := fun k hk ↦ by
    apply hu_not_pow (- (k : ℤ))
    rw [zpow_neg, zpow_natCast]
    have h1 : q ^ k = u := (mul_inv_eq_one₀ hu0).mp (sub_eq_zero.mp hk).symm
    rw [h1, inv_mul_cancel₀ hu0]
  unfold tateC tateShortY tateShortX tateY bilateralTateSum
  have hlead : tateLiePos 2 (tateZetaKernel u) = tateYKernel u := by
    have hz : (1 : K) - u ≠ 0 := by simpa using hpos 0
    unfold tateLiePos tateZetaKernel tateYKernel
    field_simp [hz]
    ring
  have hterm : ∀ n : ℕ,
      tateLiePos 2 (tateZetaKernel (q ^ (n + 1) * u)) +
        tateLieNeg 2 (tateZetaKernel (q ^ (n + 1) * u⁻¹)) =
      tateYKernel (q ^ (n + 1) * u) + tateYKernel (q ^ (n + 1) * u⁻¹)⁻¹ := by
    intro n
    have hp := hpos (n + 1)
    have hn := hneg (n + 1)
    have hp_eq : tateLiePos 2 (tateZetaKernel (q ^ (n + 1) * u)) =
        tateYKernel (q ^ (n + 1) * u) := by
      unfold tateLiePos tateZetaKernel tateYKernel
      field_simp [hp]; ring
    have hn_eq : ∀ {v : K}, (1 : K) - v ≠ 0 →
        tateLieNeg 2 (tateZetaKernel v) = tateYKernel v⁻¹ := by
      intro v hv1
      rw [tateYKernel_inv_eq]
      unfold tateLieNeg tateZetaKernel
      norm_num
      field_simp [hv1]; ring
    rw [hp_eq, hn_eq hn]
  simp_rw [hlead, hterm]
  ring

/-- **Joint Degree-5 / Degree-4 Ultrametric Taylor Expansion of `tateZeta` and `tateShortX`
around `u ∉ q^ℤ`**:
For `0 < ‖q‖ < 1` and `u ≠ 0` with `u ∉ q^ℤ`, there exist `δ > 0` and `M > 0` such that for every
`t : K` with `‖t‖ ≤ δ`:
- `‖tateZeta (u * (1 + t)) q - (tateZeta u q + ∑_{k=1}^5 C_k(u) t^k)‖ ≤ M * ‖t‖ ^ 6`, and
- `‖tateShortX (u * (1 + t)) q - (tateShortX u q + ∑_{k=1}^4 D_k(u) t^k)‖ ≤ M * ‖t‖ ^ 5`. -/
theorem tateZeta_and_tateShortX_mul_one_add_approx {u q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu0 : u ≠ 0) (hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1) :
    ∃ (δ M : ℝ), 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < M ∧ ∀ {t : K}, ‖t‖ ≤ δ →
      ‖tateZeta (u * (1 + t)) q -
          (tateZeta u q + tateC 1 u q * t + tateC 2 u q * t ^ 2 + tateC 3 u q * t ^ 3 +
            tateC 4 u q * t ^ 4 + tateC 5 u q * t ^ 5)‖ ≤ M * ‖t‖ ^ 6 ∧
      ‖tateShortX (u * (1 + t)) q -
          (tateShortX u q + tateD 1 u q * t + tateD 2 u q * t ^ 2 + tateD 3 u q * t ^ 3 +
            tateD 4 u q * t ^ 4)‖ ≤ M * ‖t‖ ^ 5 := by
  have hpos_ne : ∀ k : ℕ, (1 : K) - q ^ k * u ≠ 0 := fun k ↦
    sub_ne_zero.mpr (Ne.symm (by simpa only [zpow_natCast] using hu_not_pow k))
  have hneg_ne : ∀ k : ℕ, (1 : K) - q ^ k * u⁻¹ ≠ 0 := fun k hk ↦ by
    apply hu_not_pow (- (k : ℤ))
    rw [zpow_neg, zpow_natCast]
    have h1 : q ^ k = u := (mul_inv_eq_one₀ hu0).mp (sub_eq_zero.mp hk).symm
    rw [h1, inv_mul_cancel₀ hu0]
  obtain ⟨_, C₁, hC₁, hb₁⟩ := eventually_norm_tateZetaKernel_shift_le (w := u) hq1
  obtain ⟨_, C₂, hC₂, hb₂⟩ := eventually_norm_tateZetaKernel_shift_le (w := u⁻¹) hq1
  let B : ℝ := max (max C₁ C₂) (max 1 ‖tateZetaKernel u‖)
  have hB1 : 1 ≤ B := (le_max_left 1 _).trans (le_max_right _ _)
  have hB_pos : 0 < B := zero_lt_one.trans_le hB1
  let δ : ℝ := (1 / 2) / B
  have hδ_pos : 0 < δ := div_pos (by norm_num) hB_pos
  have hδ_half : δ ≤ 1 / 2 := div_le_self (by norm_num) hB1
  let M : ℝ := B ^ 9
  have hM_pos : 0 < M := pow_pos hB_pos 9
  refine ⟨δ, M, hδ_pos, hδ_half, hM_pos, fun {t} ht ↦ ?_⟩
  have ht_lt1 : ‖t‖ < 1 := ht.trans_lt (hδ_half.trans_lt (by norm_num))
  have h1pt_norm : ‖(1 : K) + t‖ = 1 := (by simpa only [sub_neg_eq_add] using (norm_one_sub_eq_one_of_lt_one (v := -t) (by simpa only [norm_neg] using ht_lt1)))
  have h1pt_ne0 : (1 : K) + t ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1pt_norm; exact zero_ne_one h1pt_norm
  have hw_denom : ∀ {w : K}, ‖w‖ ≤ B →
      ‖(1 : K) - w * t‖ = 1 ∧ (1 : K) - w * t ≠ 0 ∧
      ‖(1 : K) + (w + 1) * t‖ = 1 ∧ (1 : K) + (w + 1) * t ≠ 0 := by
    intro w hwB
    have hw1B : ‖w + 1‖ ≤ B :=
      (IsUltrametricDist.norm_add_le_max w 1).trans
        (max_le hwB (by simpa only [norm_one] using hB1))
    have hwt_lt : ‖w * t‖ < 1 := by
      rw [norm_mul]
      calc ‖w‖ * ‖t‖ ≤ B * δ := mul_le_mul hwB ht (norm_nonneg t) hB_pos.le
        _ = 1 / 2 := mul_div_cancel₀ (1 / 2) hB_pos.ne'
        _ < 1 := by norm_num
    have hw1t_lt : ‖(w + 1) * t‖ < 1 := by
      rw [norm_mul]
      calc ‖w + 1‖ * ‖t‖ ≤ B * δ := mul_le_mul hw1B ht (norm_nonneg t) hB_pos.le
        _ = 1 / 2 := mul_div_cancel₀ (1 / 2) hB_pos.ne'
        _ < 1 := by norm_num
    have hn1 : ‖(1 : K) - w * t‖ = 1 := norm_one_sub_eq_one_of_lt_one hwt_lt
    have hn2 : ‖(1 : K) + (w + 1) * t‖ = 1 := (by simpa only [sub_neg_eq_add] using (norm_one_sub_eq_one_of_lt_one (v := -((w+1)*t)) (by simpa only [norm_neg] using hw1t_lt)))
    refine ⟨hn1, fun h0 ↦ zero_ne_one (by rwa [h0, norm_zero] at hn1),
      hn2, fun h0 ↦ zero_ne_one (by rwa [h0, norm_zero] at hn2)⟩
  have hwu_B : ‖tateZetaKernel u‖ ≤ B := (le_max_right 1 _).trans (le_max_right _ _)
  have hwn_B : ∀ n : ℕ, ‖tateZetaKernel (q ^ (n + 1) * u)‖ ≤ B := fun n ↦
    ((hb₁ (n + 1) (by omega)).1).trans
      ((mul_le_of_le_one_right (zero_le_one.trans hC₁) (pow_le_one₀ (norm_nonneg q) hq1.le)).trans
        ((le_max_left C₁ C₂).trans (le_max_left _ _)))
  have hwn'_B : ∀ n : ℕ, ‖tateZetaKernel (q ^ (n + 1) * u⁻¹)‖ ≤ B := fun n ↦
    ((hb₂ (n + 1) (by omega)).1).trans
      ((mul_le_of_le_one_right (zero_le_one.trans hC₂) (pow_le_one₀ (norm_nonneg q) hq1.le)).trans
        ((le_max_right C₁ C₂).trans (le_max_left _ _)))
  have hremZ_pos : ∀ {w : K}, ‖w‖ ≤ B →
      ‖t ^ 6 * w ^ 6 * (w + 1) / (1 - w * t)‖ ≤ ‖w‖ * B ^ 6 * ‖t‖ ^ 6 := by
    intro w hwB
    obtain ⟨hn1, _, _, _⟩ := hw_denom hwB
    have hw1B : ‖w + 1‖ ≤ B :=
      (IsUltrametricDist.norm_add_le_max w 1).trans
        (max_le hwB (by simpa only [norm_one] using hB1))
    rw [norm_div, hn1, div_one, norm_mul, norm_mul, norm_pow, norm_pow]
    have h6 : ‖w‖ ^ 6 * ‖w + 1‖ ≤ ‖w‖ * B ^ 6 := by
      rw [pow_succ', mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
      calc ‖w‖ ^ 5 * ‖w + 1‖ ≤ B ^ 5 * B :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hwB 5) hw1B
              (norm_nonneg _) (pow_nonneg hB_pos.le 5)
        _ = B ^ 6 := by ring
    calc ‖t‖ ^ 6 * ‖w‖ ^ 6 * ‖w + 1‖ = (‖w‖ ^ 6 * ‖w + 1‖) * ‖t‖ ^ 6 := by ring
      _ ≤ (‖w‖ * B ^ 6) * ‖t‖ ^ 6 :=
          mul_le_mul_of_nonneg_right h6 (pow_nonneg (norm_nonneg t) 6)
  have hremZ_neg : ∀ {w : K}, ‖w‖ ≤ B →
      ‖-t ^ 6 * w * (w + 1) ^ 6 / (1 + (w + 1) * t)‖ ≤ ‖w‖ * B ^ 6 * ‖t‖ ^ 6 := by
    intro w hwB
    obtain ⟨_, _, hn2, _⟩ := hw_denom hwB
    have hw1B : ‖w + 1‖ ≤ B :=
      (IsUltrametricDist.norm_add_le_max w 1).trans
        (max_le hwB (by simpa only [norm_one] using hB1))
    rw [norm_div, hn2, div_one, norm_mul, norm_mul, norm_neg, norm_pow, norm_pow]
    calc ‖t‖ ^ 6 * ‖w‖ * ‖w + 1‖ ^ 6 = ‖w‖ * ‖w + 1‖ ^ 6 * ‖t‖ ^ 6 := by ring
      _ ≤ ‖w‖ * B ^ 6 * ‖t‖ ^ 6 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw1B 6) (norm_nonneg w))
            (pow_nonneg (norm_nonneg t) 6)
  have hpoly_B2 : ∀ {w : K}, ‖w‖ ≤ B →
      ‖(5 : K) * t * w ^ 2 + 4 * t * w - 6 * w - 5‖ ≤ B ^ 2 ∧
      ‖(5 : K) * t * w ^ 2 + 6 * t * w + t + 6 * w + 1‖ ≤ B ^ 2 := by
    intro w hwB
    have h1_B2 : 1 ≤ B ^ 2 := by nlinarith
    have hw_B2 : ‖w‖ ≤ B ^ 2 := hwB.trans (by nlinarith)
    have htw_B2 : ∀ c : ℕ, ‖(c : K) * t * w‖ ≤ B ^ 2 := fun c ↦ by
      rw [norm_mul, norm_mul]
      calc ‖(c : K)‖ * ‖t‖ * ‖w‖ ≤ 1 * 1 * B :=
            mul_le_mul (mul_le_mul (IsUltrametricDist.norm_natCast_le_one K c) ht_lt1.le
              (norm_nonneg t) zero_le_one) hwB (norm_nonneg w) (by norm_num)
        _ ≤ B ^ 2 := by nlinarith
    have htw2_B2 : ‖(5 : K) * t * w ^ 2‖ ≤ B ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow]
      calc ‖(5 : K)‖ * ‖t‖ * ‖w‖ ^ 2 ≤ 1 * 1 * B ^ 2 :=
            mul_le_mul (mul_le_mul (IsUltrametricDist.norm_natCast_le_one K 5) ht_lt1.le
              (norm_nonneg t) zero_le_one) (pow_le_pow_left₀ (norm_nonneg w) hwB 2)
              (pow_nonneg (norm_nonneg w) 2) (by norm_num)
        _ = B ^ 2 := by ring
    have hcw_B2 : ‖(6 : K) * w‖ ≤ B ^ 2 := by
      rw [norm_mul]
      calc ‖(6 : K)‖ * ‖w‖ ≤ 1 * B ^ 2 :=
            mul_le_mul (IsUltrametricDist.norm_natCast_le_one K 6) hw_B2 (norm_nonneg w) zero_le_one
        _ = B ^ 2 := one_mul _
    constructor
    · simp only [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
        (by rw [norm_neg]; exact (IsUltrametricDist.norm_natCast_le_one K 5).trans h1_B2))
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
        (by rw [norm_neg]; exact hcw_B2))
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le htw2_B2 (htw_B2 4))
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
        (by simpa only [norm_one] using h1_B2))
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hcw_B2)
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (ht_lt1.le.trans h1_B2))
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le htw2_B2 (htw_B2 6))
  have hremX_pos : ∀ {w : K}, ‖w‖ ≤ B →
      ‖-t ^ 5 * w ^ 5 * (w + 1) * (5 * t * w ^ 2 + 4 * t * w - 6 * w - 5) / (1 - w * t) ^ 2‖ ≤
        ‖w‖ * B ^ 7 * ‖t‖ ^ 5 := by
    intro w hwB
    obtain ⟨hn1, _, _, _⟩ := hw_denom hwB
    have hw1B : ‖w + 1‖ ≤ B :=
      (IsUltrametricDist.norm_add_le_max w 1).trans
        (max_le hwB (by simpa only [norm_one] using hB1))
    rw [norm_div, norm_pow, hn1, one_pow, div_one, norm_mul, norm_mul, norm_mul, norm_neg,
      norm_pow, norm_pow]
    have h5 : ‖w‖ ^ 5 * ‖w + 1‖ * ‖(5 : K) * t * w ^ 2 + 4 * t * w - 6 * w - 5‖ ≤ ‖w‖ * B ^ 7 := by
      rw [pow_succ', mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
      calc ‖w‖ ^ 4 * (‖w + 1‖ * ‖(5 : K) * t * w ^ 2 + 4 * t * w - 6 * w - 5‖)
          ≤ B ^ 4 * (B * B ^ 2) := mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hwB 4)
            (mul_le_mul hw1B (hpoly_B2 hwB).1 (norm_nonneg _) hB_pos.le)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (pow_nonneg hB_pos.le 4)
        _ = B ^ 7 := by ring
    calc ‖t‖ ^ 5 * ‖w‖ ^ 5 * ‖w + 1‖ * ‖(5 : K) * t * w ^ 2 + 4 * t * w - 6 * w - 5‖
        = (‖w‖ ^ 5 * ‖w + 1‖ * ‖(5 : K) * t * w ^ 2 + 4 * t * w - 6 * w - 5‖) * ‖t‖ ^ 5 := by ring
      _ ≤ (‖w‖ * B ^ 7) * ‖t‖ ^ 5 :=
          mul_le_mul_of_nonneg_right h5 (pow_nonneg (norm_nonneg t) 5)
  have hremX_neg : ∀ {w : K}, ‖w‖ ≤ B →
      ‖-t ^ 5 * w * (w + 1) ^ 5 * (5 * t * w ^ 2 + 6 * t * w + t + 6 * w + 1) /
          (1 + (w + 1) * t) ^ 2‖ ≤ ‖w‖ * B ^ 7 * ‖t‖ ^ 5 := by
    intro w hwB
    obtain ⟨_, _, hn2, _⟩ := hw_denom hwB
    have hw1B : ‖w + 1‖ ≤ B :=
      (IsUltrametricDist.norm_add_le_max w 1).trans
        (max_le hwB (by simpa only [norm_one] using hB1))
    rw [norm_div, norm_pow, hn2, one_pow, div_one, norm_mul, norm_mul, norm_mul, norm_neg,
      norm_pow, norm_pow]
    have h5 : ‖w + 1‖ ^ 5 * ‖(5 : K) * t * w ^ 2 + 6 * t * w + t + 6 * w + 1‖ ≤ B ^ 7 := by
      calc ‖w + 1‖ ^ 5 * ‖(5 : K) * t * w ^ 2 + 6 * t * w + t + 6 * w + 1‖
          ≤ B ^ 5 * B ^ 2 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw1B 5)
            (hpoly_B2 hwB).2 (norm_nonneg _) (pow_nonneg hB_pos.le 5)
        _ = B ^ 7 := by ring
    calc ‖t‖ ^ 5 * ‖w‖ * ‖w + 1‖ ^ 5 * ‖(5 : K) * t * w ^ 2 + 6 * t * w + t + 6 * w + 1‖
        = ‖w‖ * (‖w + 1‖ ^ 5 * ‖(5 : K) * t * w ^ 2 + 6 * t * w + t + 6 * w + 1‖) * ‖t‖ ^ 5 := by ring
      _ ≤ ‖w‖ * B ^ 7 * ‖t‖ ^ 5 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (norm_nonneg w))
            (pow_nonneg (norm_nonneg t) 5)
  constructor
  · -- Part 1: `tateZeta (u * (1 + t)) q` degree-5 Taylor bound:
    let sc : ℕ → K := fun n ↦
      (tateZetaKernel (q ^ (n + 1) * (u * (1 + t))) -
          tateZetaKernel (q ^ (n + 1) * (u * (1 + t))⁻¹)) -
        (tateZetaKernel (q ^ (n + 1) * u) - tateZetaKernel (q ^ (n + 1) * u⁻¹))
    let sp : ℕ → K := fun n ↦
      ∑ k ∈ Finset.range 5,
        (tateLiePos (k + 1) (tateZetaKernel (q ^ (n + 1) * u)) +
          tateLieNeg (k + 1) (tateZetaKernel (q ^ (n + 1) * u⁻¹))) * t ^ (k + 1)
    have hsc_sum : Summable sc :=
      ((summable_tateZetaKernel_shift hq1 (u * (1 + t))).sub
        (summable_tateZetaKernel_shift hq1 (u * (1 + t))⁻¹)).sub
      ((summable_tateZetaKernel_shift hq1 u).sub
        (summable_tateZetaKernel_shift hq1 u⁻¹))
    have hck_sum : ∀ k : ℕ, 1 ≤ k → Summable (fun n : ℕ ↦
        (tateLiePos k (tateZetaKernel (q ^ (n + 1) * u)) +
          tateLieNeg k (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) := fun k hk ↦
      (summable_tateLiePos_shift hq1 u hk).add (summable_tateLieNeg_shift hq1 u k)
    have hsp_sum : Summable sp :=
      summable_sum fun k _ ↦ (hck_sum (k + 1) (by omega)).mul_right (t ^ (k + 1))
    have hsp_tsum : ∑' n : ℕ, sp n =
        (∑' n : ℕ, (tateLiePos 1 (tateZetaKernel (q ^ (n + 1) * u)) +
            tateLieNeg 1 (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) * t +
        (∑' n : ℕ, (tateLiePos 2 (tateZetaKernel (q ^ (n + 1) * u)) +
            tateLieNeg 2 (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) * t ^ 2 +
        (∑' n : ℕ, (tateLiePos 3 (tateZetaKernel (q ^ (n + 1) * u)) +
            tateLieNeg 3 (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) * t ^ 3 +
        (∑' n : ℕ, (tateLiePos 4 (tateZetaKernel (q ^ (n + 1) * u)) +
            tateLieNeg 4 (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) * t ^ 4 +
        (∑' n : ℕ, (tateLiePos 5 (tateZetaKernel (q ^ (n + 1) * u)) +
            tateLieNeg 5 (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) * t ^ 5 := by
      dsimp only [sp]
      rw [Summable.tsum_finsetSum (fun k _ ↦ (hck_sum (k + 1) (by omega)).mul_right (t ^ (k + 1)))]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        tsum_mul_right, pow_one]
    have hdiff_Z : tateZeta (u * (1 + t)) q -
        (tateZeta u q + tateC 1 u q * t + tateC 2 u q * t ^ 2 + tateC 3 u q * t ^ 3 +
          tateC 4 u q * t ^ 4 + tateC 5 u q * t ^ 5) =
        (t ^ 6 * (tateZetaKernel u) ^ 6 * (tateZetaKernel u + 1) /
          (1 - tateZetaKernel u * t)) + ∑' n : ℕ, (sc n - sp n) := by
      unfold tateZeta tateC
      have htsum_sub := ((summable_tateZetaKernel_shift hq1 (u * (1 + t))).sub
        (summable_tateZetaKernel_shift hq1 (u * (1 + t))⁻¹)).tsum_sub
        ((summable_tateZetaKernel_shift hq1 u).sub
          (summable_tateZetaKernel_shift hq1 u⁻¹))
      have hlead_id : tateZetaKernel (u * (1 + t)) -
          (tateZetaKernel u + tateLiePos 1 (tateZetaKernel u) * t +
            tateLiePos 2 (tateZetaKernel u) * t ^ 2 + tateLiePos 3 (tateZetaKernel u) * t ^ 3 +
            tateLiePos 4 (tateZetaKernel u) * t ^ 4 + tateLiePos 5 (tateZetaKernel u) * t ^ 5) =
          t ^ 6 * (tateZetaKernel u) ^ 6 * (tateZetaKernel u + 1) /
            (1 - tateZetaKernel u * t) := by
        rw [tateZetaKernel_mul_one_add_eq (by simpa using hpos_ne 0) (hw_denom hwu_B).2.1]
        exact tateLiePos_taylor5 (hw_denom hwu_B).2.1
      have hsc_sp := hsc_sum.tsum_sub hsp_sum
      rw [hsc_sp, hsp_tsum]
      change (1 / 2 + tateZetaKernel (u * (1 + t)) + _) - _ = _
      linear_combination hlead_id - htsum_sub
    rw [hdiff_Z]
    have hM_bound : B * B ^ 6 * ‖t‖ ^ 6 ≤ M * ‖t‖ ^ 6 := by
      dsimp only [M]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 6)
      calc B * B ^ 6 = B ^ 7 := by ring
        _ ≤ B ^ 9 := pow_le_pow_right₀ hB1 (by omega)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (hremZ_pos hwu_B).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hwu_B (pow_nonneg hB_pos.le 6))
        (pow_nonneg (norm_nonneg t) 6)).trans hM_bound)
    · refine (IsUltrametricDist.norm_tsum_le_of_forall_le fun n ↦ ?_).trans hM_bound
      have hterm_eq : sc n - sp n =
          (t ^ 6 * (tateZetaKernel (q ^ (n + 1) * u)) ^ 6 *
              (tateZetaKernel (q ^ (n + 1) * u) + 1) /
            (1 - tateZetaKernel (q ^ (n + 1) * u) * t)) +
          (-t ^ 6 * tateZetaKernel (q ^ (n + 1) * u⁻¹) *
              (tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) ^ 6 /
            (1 + (tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) * t)) := by
        dsimp only [sc, sp]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_one]
        have hp_arg : q ^ (n + 1) * (u * (1 + t)) = (q ^ (n + 1) * u) * (1 + t) := by ring
        have hn_arg : q ^ (n + 1) * (u * (1 + t))⁻¹ = (q ^ (n + 1) * u⁻¹) * (1 + t)⁻¹ := by
          rw [mul_inv]; ring
        rw [hp_arg, hn_arg, tateZetaKernel_mul_one_add_eq (hpos_ne (n + 1)) (hw_denom (hwn_B n)).2.1]
        have hneg_id := neg_tateZetaKernel_div_one_add_eq (z := q ^ (n + 1) * u⁻¹) (t := t)
          (hneg_ne (n + 1)) h1pt_ne0 (hw_denom (hwn'_B n)).2.2.2
        have hp_tay := tateLiePos_taylor5 (t := t) (hw_denom (hwn_B n)).2.1
        have hn_tay := tateLieNeg_taylor5 (t := t) (hw_denom (hwn'_B n)).2.2.2
        linear_combination hneg_id + hp_tay + hn_tay
      rw [hterm_eq]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (hremZ_pos (hwn_B n)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hwn_B n) (pow_nonneg hB_pos.le 6))
          (pow_nonneg (norm_nonneg t) 6))
      · exact (hremZ_neg (hwn'_B n)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hwn'_B n) (pow_nonneg hB_pos.le 6))
          (pow_nonneg (norm_nonneg t) 6))
  · -- Part 2: `tateShortX (u * (1 + t)) q` degree-4 Taylor bound:
    let scX : ℕ → K := fun n ↦
      (tateXKernel (q ^ (n + 1) * (u * (1 + t))) +
          tateXKernel (q ^ (n + 1) * (u * (1 + t))⁻¹)) -
        (tateXKernel (q ^ (n + 1) * u) + tateXKernel (q ^ (n + 1) * u⁻¹))
    let spX : ℕ → K := fun n ↦
      ∑ k ∈ Finset.range 4,
        (tateXLiePos (k + 1) (tateZetaKernel (q ^ (n + 1) * u)) +
          tateXLieNeg (k + 1) (tateZetaKernel (q ^ (n + 1) * u⁻¹))) * t ^ (k + 1)
    have hscX_sum : Summable scX :=
      ((summable_tateXKernel_shift hq1 (u * (1 + t))).add
        (summable_tateXKernel_shift hq1 (u * (1 + t))⁻¹)).sub
      ((summable_tateXKernel_shift hq1 u).add
        (summable_tateXKernel_shift hq1 u⁻¹))
    have hdk_sum : ∀ k : ℕ, 1 ≤ k → Summable (fun n : ℕ ↦
        (tateXLiePos k (tateZetaKernel (q ^ (n + 1) * u)) +
          tateXLieNeg k (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) := by
      intro k hk
      have hs1 := ((summable_tateLiePos_shift hq1 u (by omega : 1 ≤ k + 1)).add
        (summable_tateLieNeg_shift hq1 u (k + 1))).mul_left ((k + 1 : ℕ) : K)
      have hs2 := ((summable_tateLiePos_shift hq1 u hk).add
        (summable_tateLieNeg_shift hq1 u k)).mul_left ((k : ℕ) : K)
      refine (hs1.add hs2).congr fun n ↦ ?_
      unfold tateXLiePos tateXLieNeg; ring
    have hdk_tsum : ∀ k : ℕ, 1 ≤ k →
        tateXLiePos k (tateZetaKernel u) +
          (∑' n : ℕ, (tateXLiePos k (tateZetaKernel (q ^ (n + 1) * u)) +
            tateXLieNeg k (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) = tateD k u q := by
      intro k hk
      unfold tateD tateC
      have hs1 := (summable_tateLiePos_shift hq1 u (by omega : 1 ≤ k + 1)).add
        (summable_tateLieNeg_shift hq1 u (k + 1))
      have hs2 := (summable_tateLiePos_shift hq1 u hk).add
        (summable_tateLieNeg_shift hq1 u k)
      have hlin : (∑' n : ℕ, (tateXLiePos k (tateZetaKernel (q ^ (n + 1) * u)) +
            tateXLieNeg k (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) =
          ((k + 1 : ℕ) : K) * (∑' n : ℕ, (tateLiePos (k + 1) (tateZetaKernel (q ^ (n + 1) * u)) +
            tateLieNeg (k + 1) (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) +
          ((k : ℕ) : K) * (∑' n : ℕ, (tateLiePos k (tateZetaKernel (q ^ (n + 1) * u)) +
            tateLieNeg k (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) := by
        rw [← tsum_mul_left, ← tsum_mul_left, ← (hs1.mul_left _).tsum_add (hs2.mul_left _)]
        refine tsum_congr fun n ↦ ?_
        unfold tateXLiePos tateXLieNeg; ring
      rw [hlin]
      unfold tateXLiePos
      ring
    have hspX_sum : Summable spX :=
      summable_sum fun k _ ↦ (hdk_sum (k + 1) (by omega)).mul_right (t ^ (k + 1))
    have hspX_tsum : ∑' n : ℕ, spX n =
        (tateD 1 u q - tateXLiePos 1 (tateZetaKernel u)) * t +
        (tateD 2 u q - tateXLiePos 2 (tateZetaKernel u)) * t ^ 2 +
        (tateD 3 u q - tateXLiePos 3 (tateZetaKernel u)) * t ^ 3 +
        (tateD 4 u q - tateXLiePos 4 (tateZetaKernel u)) * t ^ 4 := by
      dsimp only [spX]
      rw [Summable.tsum_finsetSum (fun k _ ↦ (hdk_sum (k + 1) (by omega)).mul_right (t ^ (k + 1)))]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        tsum_mul_right, pow_one]
      have hd1 := hdk_tsum 1 (by omega)
      have hd2 := hdk_tsum 2 (by omega)
      have hd3 := hdk_tsum 3 (by omega)
      have hd4 := hdk_tsum 4 (by omega)
      change _ * t + _ * t ^ 2 + _ * t ^ 3 +
          (∑' x : ℕ, (tateXLiePos 4 (tateZetaKernel (q ^ (x + 1) * u)) +
            tateXLieNeg 4 (tateZetaKernel (q ^ (x + 1) * u⁻¹)))) * t ^ 4 = _
      change _ * t + _ * t ^ 2 +
          (∑' x : ℕ, (tateXLiePos 3 (tateZetaKernel (q ^ (x + 1) * u)) +
            tateXLieNeg 3 (tateZetaKernel (q ^ (x + 1) * u⁻¹)))) * t ^ 3 + _ = _
      change _ * t +
          (∑' x : ℕ, (tateXLiePos 2 (tateZetaKernel (q ^ (x + 1) * u)) +
            tateXLieNeg 2 (tateZetaKernel (q ^ (x + 1) * u⁻¹)))) * t ^ 2 + _ + _ = _
      linear_combination hd1 * t + hd2 * t ^ 2 + hd3 * t ^ 3 + hd4 * t ^ 4
    have hdiff_X : tateShortX (u * (1 + t)) q -
        (tateShortX u q + tateD 1 u q * t + tateD 2 u q * t ^ 2 + tateD 3 u q * t ^ 3 +
          tateD 4 u q * t ^ 4) =
        (-t ^ 5 * (tateZetaKernel u) ^ 5 * (tateZetaKernel u + 1) *
            (5 * t * (tateZetaKernel u) ^ 2 + 4 * t * tateZetaKernel u -
              6 * tateZetaKernel u - 5) /
          (1 - tateZetaKernel u * t) ^ 2) + ∑' n : ℕ, (scX n - spX n) := by
      unfold tateShortX
      rw [tateX_eq_series (u * (1 + t)) q, tateX_eq_series u q]
      have htsum_sub := ((summable_tateXKernel_shift hq1 (u * (1 + t))).add
        (summable_tateXKernel_shift hq1 (u * (1 + t))⁻¹)).tsum_sub
        ((summable_tateXKernel_shift hq1 u).add
          (summable_tateXKernel_shift hq1 u⁻¹))
      have hlead_id : tateXKernel (u * (1 + t)) -
          (tateXKernel u + tateXLiePos 1 (tateZetaKernel u) * t +
            tateXLiePos 2 (tateZetaKernel u) * t ^ 2 +
            tateXLiePos 3 (tateZetaKernel u) * t ^ 3 +
            tateXLiePos 4 (tateZetaKernel u) * t ^ 4) =
          -t ^ 5 * (tateZetaKernel u) ^ 5 * (tateZetaKernel u + 1) *
              (5 * t * (tateZetaKernel u) ^ 2 + 4 * t * tateZetaKernel u -
                6 * tateZetaKernel u - 5) /
            (1 - tateZetaKernel u * t) ^ 2 := by
        have hu1 : (1 : K) - u ≠ 0 := by simpa using hpos_ne 0
        rw [tateXKernel_mul_one_add_eq hu1 (hw_denom hwu_B).2.1,
          tateXKernel_eq_zeta_mul_add_one hu1]
        exact tateXLiePos_taylor4 (hw_denom hwu_B).2.1
      have hsc_sp := hscX_sum.tsum_sub hspX_sum
      rw [hsc_sp, hspX_tsum]
      change (tateXKernel (u * (1 + t)) + _ - 2 * tateS 1 q + 1 / 12) - _ = _
      linear_combination hlead_id - htsum_sub
    rw [hdiff_X]
    have hM_bound : B * B ^ 7 * ‖t‖ ^ 5 ≤ M * ‖t‖ ^ 5 := by
      dsimp only [M]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 5)
      calc B * B ^ 7 = B ^ 8 := by ring
        _ ≤ B ^ 9 := pow_le_pow_right₀ hB1 (by omega)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (hremX_pos hwu_B).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hwu_B (pow_nonneg hB_pos.le 7))
        (pow_nonneg (norm_nonneg t) 5)).trans hM_bound)
    · refine (IsUltrametricDist.norm_tsum_le_of_forall_le fun n ↦ ?_).trans hM_bound
      have hterm_eq : scX n - spX n =
          (-t ^ 5 * (tateZetaKernel (q ^ (n + 1) * u)) ^ 5 *
              (tateZetaKernel (q ^ (n + 1) * u) + 1) *
              (5 * t * (tateZetaKernel (q ^ (n + 1) * u)) ^ 2 +
                4 * t * tateZetaKernel (q ^ (n + 1) * u) -
                6 * tateZetaKernel (q ^ (n + 1) * u) - 5) /
            (1 - tateZetaKernel (q ^ (n + 1) * u) * t) ^ 2) +
          (-t ^ 5 * tateZetaKernel (q ^ (n + 1) * u⁻¹) *
              (tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) ^ 5 *
              (5 * t * (tateZetaKernel (q ^ (n + 1) * u⁻¹)) ^ 2 +
                6 * t * tateZetaKernel (q ^ (n + 1) * u⁻¹) + t +
                6 * tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) /
            (1 + (tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) * t) ^ 2) := by
        dsimp only [scX, spX]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_one]
        have hp_arg : q ^ (n + 1) * (u * (1 + t)) = (q ^ (n + 1) * u) * (1 + t) := by ring
        have hn_arg : q ^ (n + 1) * (u * (1 + t))⁻¹ = (q ^ (n + 1) * u⁻¹) * (1 + t)⁻¹ := by
          rw [mul_inv]; ring
        rw [hp_arg, hn_arg,
          tateXKernel_mul_one_add_eq (hpos_ne (n + 1)) (hw_denom (hwn_B n)).2.1,
          tateXKernel_div_one_add_eq (hneg_ne (n + 1)) h1pt_ne0 (hw_denom (hwn'_B n)).2.2.2,
          tateXKernel_eq_zeta_mul_add_one (hpos_ne (n + 1)),
          tateXKernel_eq_zeta_mul_add_one (hneg_ne (n + 1))]
        have hp_tay := tateXLiePos_taylor4 (t := t) (hw_denom (hwn_B n)).2.1
        have hn_tay := tateXLieNeg_taylor4 (t := t) (hw_denom (hwn'_B n)).2.2.2
        linear_combination hp_tay + hn_tay
      rw [hterm_eq]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (hremX_pos (hwn_B n)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hwn_B n) (pow_nonneg hB_pos.le 7))
          (pow_nonneg (norm_nonneg t) 5))
      · exact (hremX_neg (hwn'_B n)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hwn'_B n) (pow_nonneg hB_pos.le 7))
          (pow_nonneg (norm_nonneg t) 5))

/-- **Laurent–Eisenstein Expansion of `tateZeta (1 + t) q` and `tateShortX (1 + t) q` around `t = 0`**:
For `‖q‖ < 1` and every `t : K` with `0 < ‖t‖ ≤ 1 / 2`:
- `‖t * tateZeta (1 + t) q - (-1 - t / 2 + 2 s₁ t² - s₁ t³ + ((s₃ + 2 s₁)/3) t⁴ - ((s₃ + s₁)/2) t⁵ + (s₅/60 + 7 s₃/12 + 2 s₁/5) t⁶)‖ ≤ ‖t‖ ^ 7`,
- `‖t ^ 2 * tateShortX (1 + t) q - (1 + t + t² / 12 + s₃ t⁴ - s₃ t⁵ + (s₅/12 + 11 s₃/12) t⁶)‖ ≤ ‖t‖ ^ 7`. -/
theorem tateZeta_and_tateShortX_one_add_approx {q : K} (hq1 : ‖q‖ < 1) :
    ∀ {t : K}, t ≠ 0 → ‖t‖ ≤ 1 / 2 →
      ‖t * tateZeta (1 + t) q -
          (-1 - t / 2 + 2 * tateS 1 q * t ^ 2 - tateS 1 q * t ^ 3 +
            ((tateS 3 q + 2 * tateS 1 q) / 3) * t ^ 4 -
            ((tateS 3 q + tateS 1 q) / 2) * t ^ 5 +
            (tateS 5 q / 60 + 7 * tateS 3 q / 12 + 2 * tateS 1 q / 5) * t ^ 6)‖ ≤ ‖t‖ ^ 7 ∧
      ‖t ^ 2 * tateShortX (1 + t) q -
          (1 + t + t ^ 2 / 12 + tateS 3 q * t ^ 4 - tateS 3 q * t ^ 5 +
            (tateS 5 q / 12 + 11 * tateS 3 q / 12) * t ^ 6)‖ ≤ ‖t‖ ^ 7 := by
  intro t ht0 ht_half
  have ht_lt1 : ‖t‖ < 1 := ht_half.trans_lt (by norm_num)
  have h1pt_norm : ‖(1 : K) + t‖ = 1 := (by simpa only [sub_neg_eq_add] using (norm_one_sub_eq_one_of_lt_one (v := -t) (by simpa only [norm_neg] using ht_lt1)))
  have h1pt_ne0 : (1 : K) + t ≠ 0 := fun h0 ↦
    zero_ne_one (by rwa [h0, norm_zero] at h1pt_norm)
  have hqn_lt : ∀ n : ℕ, ‖q ^ (n + 1)‖ < 1 := fun n ↦ by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  have hqn_ne : ∀ n : ℕ, (1 : K) - q ^ (n + 1) ≠ 0 := fun n h0 ↦ by
    have hn := norm_one_sub_eq_one_of_lt_one (hqn_lt n)
    rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have hwn_lt : ∀ n : ℕ, ‖tateZetaKernel (q ^ (n + 1))‖ < 1 := fun n ↦ by
    rw [norm_tateZetaKernel_of_norm_one_sub (norm_one_sub_eq_one_of_lt_one (hqn_lt n))]
    exact hqn_lt n
  have hwn1_eq : ∀ n : ℕ, ‖tateZetaKernel (q ^ (n + 1)) + 1‖ = 1 := fun n ↦ by
    rw [add_comm]; exact (by simpa only [sub_neg_eq_add] using (norm_one_sub_eq_one_of_lt_one (v := -(tateZetaKernel (q ^ (n + 1)))) (by simpa only [norm_neg] using hwn_lt n)))
  have hden1 : ∀ n : ℕ, ‖(1 : K) - tateZetaKernel (q ^ (n + 1)) * t‖ = 1 ∧
      (1 : K) - tateZetaKernel (q ^ (n + 1)) * t ≠ 0 := fun n ↦ by
    have hlt : ‖tateZetaKernel (q ^ (n + 1)) * t‖ < 1 := by
      rw [norm_mul]
      calc ‖tateZetaKernel (q ^ (n + 1))‖ * ‖t‖
          ≤ ‖tateZetaKernel (q ^ (n + 1))‖ * 1 :=
            mul_le_mul_of_nonneg_left ht_lt1.le (norm_nonneg _)
        _ = ‖tateZetaKernel (q ^ (n + 1))‖ := mul_one _
        _ < 1 := hwn_lt n
    have hn := norm_one_sub_eq_one_of_lt_one hlt
    exact ⟨hn, fun h0 ↦ zero_ne_one (by rwa [h0, norm_zero] at hn)⟩
  have hden2 : ∀ n : ℕ, ‖(1 : K) + (tateZetaKernel (q ^ (n + 1)) + 1) * t‖ = 1 ∧
      (1 : K) + (tateZetaKernel (q ^ (n + 1)) + 1) * t ≠ 0 := fun n ↦ by
    have hlt : ‖(tateZetaKernel (q ^ (n + 1)) + 1) * t‖ < 1 := by
      rw [norm_mul, hwn1_eq n, one_mul]; exact ht_lt1
    have hn : ‖(1 : K) + (tateZetaKernel (q ^ (n + 1)) + 1) * t‖ = 1 := by
      simpa only [sub_neg_eq_add] using (norm_one_sub_eq_one_of_lt_one (v := -((tateZetaKernel (q ^ (n + 1)) + 1) * t)) (by simpa only [norm_neg] using hlt))
    exact ⟨hn, fun h0 ↦ zero_ne_one (by rwa [h0, norm_zero] at hn)⟩
  -- Express Eulerian combinations at `v = q ^ (n + 1)` in terms of `w_n = tateZetaKernel (q ^ (n + 1))`:
  have heul_sum :
      (∑' n : ℕ, tateXKernel (q ^ (n + 1))) = tateS 1 q ∧
      (∑' n : ℕ, eulerianRat3 (q ^ (n + 1))) = tateS 3 q ∧
      (∑' n : ℕ, eulerianRat5 (q ^ (n + 1))) = tateS 5 q :=
    ⟨tsum_eulerianRat1_eq_tateS1 hq1, tsum_eulerianRat3_eq_tateS3 hq1,
      tsum_eulerianRat5_eq_tateS5 hq1⟩
  have hnat_pow_le1 : ∀ (c : ℕ) {v : K}, ‖v‖ < 1 → ∀ k : ℕ, ‖(c : K) * v ^ k‖ ≤ 1 := by
    intro c v hv k
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg v) hv.le) |>.trans
      (IsUltrametricDist.norm_natCast_le_one K c)
  have hsE1 : Summable (fun n : ℕ ↦ tateXKernel (q ^ (n + 1))) := by
    have hs := summable_tateXKernel_shift hq1 1
    simpa only [mul_one] using hs
  have hsE3 : Summable (fun n : ℕ ↦ eulerianRat3 (q ^ (n + 1))) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
    refine squeeze_zero_norm (fun n ↦ ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp (tendsto_add_atTop_nat 1))
    dsimp only [Function.comp_def, eulerianRat3]
    rw [norm_div, norm_pow, norm_one_sub_eq_one_of_lt_one (hqn_lt n), one_pow, div_one,
      norm_mul, norm_pow]
    refine mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) _) ?_
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by simp))
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hqn_lt n).le
    · simpa only [Nat.cast_ofNat, pow_one] using hnat_pow_le1 4 (hqn_lt n) 1
  have hsE5 : Summable (fun n : ℕ ↦ eulerianRat5 (q ^ (n + 1))) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
    refine squeeze_zero_norm (fun n ↦ ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp (tendsto_add_atTop_nat 1))
    dsimp only [Function.comp_def, eulerianRat5]
    rw [norm_div, norm_pow, norm_one_sub_eq_one_of_lt_one (hqn_lt n), one_pow, div_one,
      norm_mul, norm_pow]
    refine mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) _) ?_
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by simp))
    refine (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ?_ (by simpa only [Nat.cast_ofNat, pow_one] using hnat_pow_le1 26 (hqn_lt n) 1))
    refine (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ?_ (by simpa only [Nat.cast_ofNat] using hnat_pow_le1 66 (hqn_lt n) 2))
    refine (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ?_ (by simpa only [Nat.cast_ofNat] using hnat_pow_le1 26 (hqn_lt n) 3))
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hqn_lt n).le
  have hZ_eul : ∀ {v : K}, (1 : K) - v ≠ 0 →
      let w := tateZetaKernel v
      (tateLiePos 1 w + tateLieNeg 1 w = 2 * tateXKernel v) ∧
      (tateLiePos 2 w + tateLieNeg 2 w = -tateXKernel v) ∧
      (tateLiePos 3 w + tateLieNeg 3 w = (eulerianRat3 v + 2 * tateXKernel v) / 3) ∧
      (tateLiePos 4 w + tateLieNeg 4 w = -(eulerianRat3 v + tateXKernel v) / 2) ∧
      (tateLiePos 5 w + tateLieNeg 5 w =
        eulerianRat5 v / 60 + 7 * eulerianRat3 v / 12 + 2 * tateXKernel v / 5) ∧
      (2 * w * (w + 1) = 2 * tateXKernel v) ∧
      (tateXLiePos 1 w + tateXLieNeg 1 w = 0) ∧
      (tateXLiePos 2 w + tateXLieNeg 2 w = eulerianRat3 v) ∧
      (tateXLiePos 3 w + tateXLieNeg 3 w = -eulerianRat3 v) ∧
      (tateXLiePos 4 w + tateXLieNeg 4 w = eulerianRat5 v / 12 + 11 * eulerianRat3 v / 12) := by
    intro v hv1
    dsimp only
    have hv_den2 : ((1 : K) - v) ^ 2 ≠ 0 := pow_ne_zero 2 hv1
    have hv_den4 : ((1 : K) - v) ^ 4 ≠ 0 := pow_ne_zero 4 hv1
    have hv_den6 : ((1 : K) - v) ^ 6 ≠ 0 := pow_ne_zero 6 hv1
    unfold tateXLiePos tateXLieNeg tateLiePos tateLieNeg tateZetaKernel
      tateXKernel eulerianRat3 eulerianRat5
    push_cast
    norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply mul_right_cancel₀ hv_den2; field_simp [hv1]; ring
    · apply mul_right_cancel₀ hv_den4; field_simp [hv1]; ring
    · apply mul_right_cancel₀ hv_den4; field_simp [hv1]; ring
    · apply mul_right_cancel₀ hv_den6; field_simp [hv1]; ring
    · apply mul_right_cancel₀ hv_den6; field_simp [hv1]; ring
    · apply mul_right_cancel₀ hv_den2; field_simp [hv1]; ring
    · ring
    · apply mul_right_cancel₀ hv_den4; field_simp [hv1]; ring
    · apply mul_right_cancel₀ hv_den6; field_simp [hv1]; ring
    · apply mul_right_cancel₀ hv_den6; field_simp [hv1]; ring
  constructor
  · -- Part 1: `t * tateZeta (1 + t) q`
    have hlead : t * (1 / 2 + tateZetaKernel (1 + t)) = -1 - t / 2 := by
      have hden : (1 : K) - (1 + t) = -t := by ring
      unfold tateZetaKernel
      rw [hden]
      field_simp [ht0]
      ring
    let fZ : ℕ → K := fun n ↦
      tateZetaKernel (q ^ (n + 1) * (1 + t)) - tateZetaKernel (q ^ (n + 1) * (1 + t)⁻¹)
    let pZ : ℕ → K := fun n ↦
      2 * tateXKernel (q ^ (n + 1)) * t - tateXKernel (q ^ (n + 1)) * t ^ 2 +
        ((eulerianRat3 (q ^ (n + 1)) + 2 * tateXKernel (q ^ (n + 1))) / 3) * t ^ 3 -
        ((eulerianRat3 (q ^ (n + 1)) + tateXKernel (q ^ (n + 1))) / 2) * t ^ 4 +
        (eulerianRat5 (q ^ (n + 1)) / 60 + 7 * eulerianRat3 (q ^ (n + 1)) / 12 +
          2 * tateXKernel (q ^ (n + 1)) / 5) * t ^ 5
    have hfZ_sum : Summable fZ :=
      (summable_tateZetaKernel_shift hq1 (1 + t)).sub
        (summable_tateZetaKernel_shift hq1 (1 + t)⁻¹)
    have hpZ_sum : Summable pZ := by
      refine ((((((hsE1.mul_left 2).mul_right t).sub (hsE1.mul_right (t ^ 2))).add
        (((hsE3.add (hsE1.mul_left 2)).div_const 3).mul_right (t ^ 3))).sub
        (((hsE3.add hsE1).div_const 2).mul_right (t ^ 4))).add
        ((((hsE5.div_const 60).add ((hsE3.mul_left 7).div_const 12)).add
          ((hsE1.mul_left 2).div_const 5)).mul_right (t ^ 5)))
    have hpZ_tsum : t * (∑' n : ℕ, pZ n) =
        2 * tateS 1 q * t ^ 2 - tateS 1 q * t ^ 3 +
          ((tateS 3 q + 2 * tateS 1 q) / 3) * t ^ 4 -
          ((tateS 3 q + tateS 1 q) / 2) * t ^ 5 +
          (tateS 5 q / 60 + 7 * tateS 3 q / 12 + 2 * tateS 1 q / 5) * t ^ 6 := by
      dsimp only [pZ]
      have h1 := ((hsE1.mul_left 2).mul_right t)
      have h2 := (hsE1.mul_right (t ^ 2))
      have h3 := (((hsE3.add (hsE1.mul_left 2)).div_const 3).mul_right (t ^ 3))
      have h4 := (((hsE3.add hsE1).div_const 2).mul_right (t ^ 4))
      have h5 := ((((hsE5.div_const 60).add ((hsE3.mul_left 7).div_const 12)).add
        ((hsE1.mul_left 2).div_const 5)).mul_right (t ^ 5))
      rw [((((h1.sub h2).add h3).sub h4).tsum_add h5),
        (((h1.sub h2).add h3).tsum_sub h4),
        ((h1.sub h2).tsum_add h3),
        (h1.tsum_sub h2)]
      simp only [tsum_mul_right, tsum_mul_left, tsum_div_const,
        hsE3.tsum_add (hsE1.mul_left 2), hsE3.tsum_add hsE1,
        ((hsE5.div_const 60).add ((hsE3.mul_left 7).div_const 12)).tsum_add
          ((hsE1.mul_left 2).div_const 5),
        (hsE5.div_const 60).tsum_add ((hsE3.mul_left 7).div_const 12),
        tsum_mul_left, tsum_div_const, heul_sum.1, heul_sum.2.1, heul_sum.2.2]
      ring
    have hid_Z : t * tateZeta (1 + t) q -
        (-1 - t / 2 + 2 * tateS 1 q * t ^ 2 - tateS 1 q * t ^ 3 +
          ((tateS 3 q + 2 * tateS 1 q) / 3) * t ^ 4 -
          ((tateS 3 q + tateS 1 q) / 2) * t ^ 5 +
          (tateS 5 q / 60 + 7 * tateS 3 q / 12 + 2 * tateS 1 q / 5) * t ^ 6) =
        t * ∑' n : ℕ, (fZ n - pZ n) := by
      unfold tateZeta
      change t * (1 / 2 + tateZetaKernel (1 + t) + ∑' n : ℕ, fZ n) - _ = _
      have hsub := hfZ_sum.tsum_sub hpZ_sum
      rw [hsub]
      linear_combination hlead + hpZ_tsum
    rw [hid_Z, norm_mul, show (7 : ℕ) = 1 + 6 by rfl, pow_add, pow_one]
    refine mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_tsum_le_of_forall_le fun n ↦ ?_)
      (norm_nonneg t)
    obtain ⟨he1, he2, he3, he4, he5, _, _, _, _, _⟩ := hZ_eul (hqn_ne n)
    have hpt : fZ n - pZ n =
        (t ^ 6 * (tateZetaKernel (q ^ (n + 1))) ^ 6 * (tateZetaKernel (q ^ (n + 1)) + 1) /
          (1 - tateZetaKernel (q ^ (n + 1)) * t)) +
        (-t ^ 6 * tateZetaKernel (q ^ (n + 1)) * (tateZetaKernel (q ^ (n + 1)) + 1) ^ 6 /
          (1 + (tateZetaKernel (q ^ (n + 1)) + 1) * t)) := by
      dsimp only [fZ, pZ]
      rw [tateZetaKernel_mul_one_add_eq (hqn_ne n) (hden1 n).2]
      have hneg_id := neg_tateZetaKernel_div_one_add_eq (z := q ^ (n + 1)) (t := t)
        (hqn_ne n) h1pt_ne0 (hden2 n).2
      have hp_tay := tateLiePos_taylor5 (t := t) (hden1 n).2
      have hn_tay := tateLieNeg_taylor5 (t := t) (hden2 n).2
      linear_combination hneg_id + hp_tay + hn_tay +
        he1 * t + he2 * t ^ 2 + he3 * t ^ 3 + he4 * t ^ 4 + he5 * t ^ 5
    rw [hpt]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · simp only [norm_div, (hden1 n).1, div_one, norm_mul, norm_pow, hwn1_eq n, mul_one]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg t) 6)
        (pow_le_one₀ (norm_nonneg _) (hwn_lt n).le)
    · simp only [norm_div, (hden2 n).1, div_one, norm_mul, norm_neg, norm_pow, hwn1_eq n,
        one_pow, mul_one]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg t) 6) (hwn_lt n).le
  · -- Part 2: `t ^ 2 * tateShortX (1 + t) q`
    have hlead : t ^ 2 * tateXKernel (1 + t) = 1 + t := by
      have hden : (1 : K) - (1 + t) = -t := by ring
      unfold tateXKernel
      rw [hden]
      field_simp [ht0]
    let fX : ℕ → K := fun n ↦
      tateXKernel (q ^ (n + 1) * (1 + t)) + tateXKernel (q ^ (n + 1) * (1 + t)⁻¹)
    let pX : ℕ → K := fun n ↦
      2 * tateXKernel (q ^ (n + 1)) + eulerianRat3 (q ^ (n + 1)) * t ^ 2 -
        eulerianRat3 (q ^ (n + 1)) * t ^ 3 +
        (eulerianRat5 (q ^ (n + 1)) / 12 + 11 * eulerianRat3 (q ^ (n + 1)) / 12) * t ^ 4
    have hfX_sum : Summable fX :=
      (summable_tateXKernel_shift hq1 (1 + t)).add
        (summable_tateXKernel_shift hq1 (1 + t)⁻¹)
    have hpX_sum : Summable pX :=
      ((((hsE1.mul_left 2).add (hsE3.mul_right (t ^ 2))).sub (hsE3.mul_right (t ^ 3))).add
        (((hsE5.div_const 12).add ((hsE3.mul_left 11).div_const 12)).mul_right (t ^ 4)))
    have hpX_tsum : ∑' n : ℕ, pX n =
        2 * tateS 1 q + tateS 3 q * t ^ 2 - tateS 3 q * t ^ 3 +
          (tateS 5 q / 12 + 11 * tateS 3 q / 12) * t ^ 4 := by
      dsimp only [pX]
      have h1 := hsE1.mul_left 2
      have h2 := hsE3.mul_right (t ^ 2)
      have h3 := hsE3.mul_right (t ^ 3)
      have h4 := (((hsE5.div_const 12).add ((hsE3.mul_left 11).div_const 12)).mul_right (t ^ 4))
      rw [(((h1.add h2).sub h3).tsum_add h4),
        ((h1.add h2).tsum_sub h3),
        (h1.tsum_add h2)]
      simp only [tsum_mul_right, tsum_mul_left, tsum_div_const,
        (hsE5.div_const 12).tsum_add ((hsE3.mul_left 11).div_const 12),
        heul_sum.1, heul_sum.2.1, heul_sum.2.2]
    have hid_X : t ^ 2 * tateShortX (1 + t) q -
        (1 + t + t ^ 2 / 12 + tateS 3 q * t ^ 4 - tateS 3 q * t ^ 5 +
          (tateS 5 q / 12 + 11 * tateS 3 q / 12) * t ^ 6) =
        t ^ 2 * ∑' n : ℕ, (fX n - pX n) := by
      unfold tateShortX
      rw [tateX_eq_series (1 + t) q]
      change t ^ 2 * (tateXKernel (1 + t) + (∑' n : ℕ, fX n) - 2 * tateS 1 q + 1 / 12) - _ = _
      have hsub := hfX_sum.tsum_sub hpX_sum
      rw [hsub, hpX_tsum]
      linear_combination hlead
    rw [hid_X, norm_mul, norm_pow, show (7 : ℕ) = 2 + 5 by rfl, pow_add]
    refine mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_tsum_le_of_forall_le fun n ↦ ?_)
      (pow_nonneg (norm_nonneg t) 2)
    obtain ⟨_, _, _, _, _, he0, he1, he2, he3, he4⟩ := hZ_eul (hqn_ne n)
    have hpt : fX n - pX n =
        (-t ^ 5 * (tateZetaKernel (q ^ (n + 1))) ^ 5 * (tateZetaKernel (q ^ (n + 1)) + 1) *
            (5 * t * (tateZetaKernel (q ^ (n + 1))) ^ 2 +
              4 * t * tateZetaKernel (q ^ (n + 1)) -
              6 * tateZetaKernel (q ^ (n + 1)) - 5) /
          (1 - tateZetaKernel (q ^ (n + 1)) * t) ^ 2) +
        (-t ^ 5 * tateZetaKernel (q ^ (n + 1)) * (tateZetaKernel (q ^ (n + 1)) + 1) ^ 5 *
            (5 * t * (tateZetaKernel (q ^ (n + 1))) ^ 2 +
              6 * t * tateZetaKernel (q ^ (n + 1)) + t +
              6 * tateZetaKernel (q ^ (n + 1)) + 1) /
          (1 + (tateZetaKernel (q ^ (n + 1)) + 1) * t) ^ 2) := by
      dsimp only [fX, pX]
      rw [tateXKernel_mul_one_add_eq (hqn_ne n) (hden1 n).2,
        tateXKernel_div_one_add_eq (hqn_ne n) h1pt_ne0 (hden2 n).2]
      have hp_tay := tateXLiePos_taylor4 (t := t) (hden1 n).2
      have hn_tay := tateXLieNeg_taylor4 (t := t) (hden2 n).2
      linear_combination hp_tay + hn_tay + he0 + he1 * t + he2 * t ^ 2 + he3 * t ^ 3 + he4 * t ^ 4
    rw [hpt]
    have hwn_le1 : ‖tateZetaKernel (q ^ (n + 1))‖ ≤ 1 := (hwn_lt n).le
    have hterm_le1 : ∀ (c : ℕ) (k : ℕ),
        ‖(c : K) * t * (tateZetaKernel (q ^ (n + 1))) ^ k‖ ≤ 1 := fun c k ↦ by
      rw [norm_mul, norm_mul, norm_pow]
      calc ‖(c : K)‖ * ‖t‖ * ‖tateZetaKernel (q ^ (n + 1))‖ ^ k
          ≤ 1 * 1 * 1 := mul_le_mul
            (mul_le_mul (IsUltrametricDist.norm_natCast_le_one K c) ht_lt1.le
              (norm_nonneg t) zero_le_one)
            (pow_le_one₀ (norm_nonneg _) hwn_le1) (pow_nonneg (norm_nonneg _) k) (by norm_num)
        _ = 1 := by ring
    have h6w_le1 : ‖(6 : K) * tateZetaKernel (q ^ (n + 1))‖ ≤ 1 := by
      rw [norm_mul]
      calc ‖(6 : K)‖ * ‖tateZetaKernel (q ^ (n + 1))‖ ≤ 1 * 1 :=
            mul_le_mul (IsUltrametricDist.norm_natCast_le_one K 6) hwn_le1 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hpoly1 : ‖(5 : K) * t * (tateZetaKernel (q ^ (n + 1))) ^ 2 +
        4 * t * tateZetaKernel (q ^ (n + 1)) - 6 * tateZetaKernel (q ^ (n + 1)) - 5‖ ≤ 1 := by
      simp only [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ?_ (by rw [norm_neg]; exact IsUltrametricDist.norm_natCast_le_one K 5))
      refine (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ?_ (by rw [norm_neg]; exact h6w_le1))
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (hterm_le1 5 2) (by simpa only [pow_one, Nat.cast_ofNat] using hterm_le1 4 1))
    have hpoly2 : ‖(5 : K) * t * (tateZetaKernel (q ^ (n + 1))) ^ 2 +
        6 * t * tateZetaKernel (q ^ (n + 1)) + t +
        6 * tateZetaKernel (q ^ (n + 1)) + 1‖ ≤ 1 := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by simp))
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ h6w_le1)
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ht_lt1.le)
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (hterm_le1 5 2) (by simpa only [pow_one, Nat.cast_ofNat] using hterm_le1 6 1))
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · simp only [norm_div, (hden1 n).1, one_pow, div_one, norm_mul, norm_neg, norm_pow,
        hwn1_eq n, mul_one]
      calc ‖t‖ ^ 5 * ‖tateZetaKernel (q ^ (n + 1))‖ ^ 5 * _
          ≤ ‖t‖ ^ 5 * 1 * 1 := mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hwn_le1)
              (pow_nonneg (norm_nonneg t) 5))
            hpoly1 (norm_nonneg _) (mul_nonneg (pow_nonneg (norm_nonneg t) 5) zero_le_one)
        _ = ‖t‖ ^ 5 := by ring
    · simp only [norm_div, (hden2 n).1, one_pow, div_one, norm_mul, norm_neg, norm_pow,
        hwn1_eq n, one_pow, mul_one]
      calc ‖t‖ ^ 5 * ‖tateZetaKernel (q ^ (n + 1))‖ * _
          ≤ ‖t‖ ^ 5 * 1 * 1 := mul_le_mul
            (mul_le_mul_of_nonneg_left hwn_le1 (pow_nonneg (norm_nonneg t) 5))
            hpoly2 (norm_nonneg _) (mul_nonneg (pow_nonneg (norm_nonneg t) 5) zero_le_one)
        _ = ‖t‖ ^ 5 := by ring

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateShortA_eq {q : K} :
    tateShortA q = -5 * tateS 3 q - 1 / 48 := by
  unfold tateShortA
  rw [tateA4_eq_neg_five_mul_tateS]

theorem tateShortB_eq {q : K} (hq1 : ‖q‖ < 1) :
    tateShortB q = -7 * tateS 5 q / 12 + 1 / 864 := by
  have h12 := twelve_mul_tateA6_eq hq1
  have h4 := tateA4_eq_neg_five_mul_tateS q
  unfold tateShortB
  linear_combination (1 / 12 : K) * h12 - (1 / 12 : K) * h4

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
/-- Degree-2 `A_t ^ 2 - B_t = 0` coefficient extraction along `t = q ^ k`. -/
theorem ultrametric_sq_sub_deg2_coeff_zero {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (a₀ a₁ a₂ b₀ b₁ b₂ : K) (A B : K → K) (M : ℝ) (hM : 0 ≤ M)
    (heq : ∀ᶠ k : ℕ in atTop, (A (q ^ k)) ^ 2 - B (q ^ k) = 0)
    (hA : ∀ᶠ k : ℕ in atTop,
      ‖A (q ^ k) - (a₀ + a₁ * (q ^ k) + a₂ * (q ^ k) ^ 2)‖ ≤ M * ‖q ^ k‖ ^ 3)
    (hB : ∀ᶠ k : ℕ in atTop,
      ‖B (q ^ k) - (b₀ + b₁ * (q ^ k) + b₂ * (q ^ k) ^ 2)‖ ≤ M * ‖q ^ k‖ ^ 3) :
    a₀ ^ 2 - b₀ = 0 ∧
      2 * a₀ * a₁ - b₁ = 0 ∧
      (a₁ ^ 2 + 2 * a₀ * a₂) - b₂ = 0 := by
  have hnorm2_le : ‖(2 : K)‖ ≤ 2 := by
    simpa only [one_add_one_eq_two, norm_one] using norm_add_le (1 : K) 1
  let P_A : K → K := fun t ↦ a₀ + a₁ * t + a₂ * t ^ 2
  let P_B : K → K := fun t ↦ b₀ + b₁ * t + b₂ * t ^ 2
  let c : ℕ → K := fun j ↦
    if j = 0 then a₀ ^ 2 - b₀
    else if j = 1 then 2 * a₀ * a₁ - b₁
    else if j = 2 then (a₁ ^ 2 + 2 * a₀ * a₂) - b₂
    else 0
  let CA : ℝ := ‖a₀‖ + ‖a₁‖ + ‖a₂‖
  let CT : ℝ := ‖2 * a₁ * a₂‖ + ‖a₂ ^ 2‖
  let M_tot : ℝ := M * (2 * CA + M) + M + CT
  have hpow_lt1 : ∀ᶠ k : ℕ in atTop, ‖q ^ k‖ ≤ 1 := by
    filter_upwards [Filter.eventually_ge_atTop 0] with k _
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq1.le
  have hbound : ∀ᶠ k : ℕ in atTop,
      ‖∑ j ∈ Finset.range 3, c j * (q ^ k) ^ j‖ ≤ M_tot * ‖q ^ k‖ ^ 3 := by
    filter_upwards [heq, hA, hB, hpow_lt1] with k hk hAk hBk htk
    set t := q ^ k
    have hPA_le : ‖P_A t‖ ≤ CA := by
      dsimp only [P_A, CA]
      have h_a := norm_add_le (a₀ + a₁ * t) (a₂ * t ^ 2)
      have h_b := norm_add_le a₀ (a₁ * t)
      have hm1 : ‖a₁ * t‖ ≤ ‖a₁‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg a₁) htk
      have hm2 : ‖a₂ * t ^ 2‖ ≤ ‖a₂‖ := by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg a₂) (pow_le_one₀ (norm_nonneg t) htk)
      linarith
    have hAt_add : ‖A t + P_A t‖ ≤ 2 * CA + M := by
      have hsplit : A t + P_A t = (A t - P_A t) + 2 * P_A t := by ring
      rw [hsplit]
      have hadd := norm_add_le (A t - P_A t) (2 * P_A t)
      have h2P : ‖(2 : K) * P_A t‖ ≤ 2 * CA := by
        rw [norm_mul]
        exact mul_le_mul hnorm2_le hPA_le (norm_nonneg _) (by norm_num)
      have hMt : M * ‖t‖ ^ 3 ≤ M :=
        mul_le_of_le_one_right hM (pow_le_one₀ (norm_nonneg t) htk)
      linarith
    have hsq_diff : ‖(A t) ^ 2 - (P_A t) ^ 2‖ ≤ M * (2 * CA + M) * ‖t‖ ^ 3 := by
      have hfac : (A t) ^ 2 - (P_A t) ^ 2 = (A t - P_A t) * (A t + P_A t) := by ring
      rw [hfac, norm_mul]
      calc ‖A t - P_A t‖ * ‖A t + P_A t‖
          ≤ (M * ‖t‖ ^ 3) * (2 * CA + M) :=
            mul_le_mul hAk hAt_add (norm_nonneg _) (mul_nonneg hM (pow_nonneg (norm_nonneg t) 3))
        _ = M * (2 * CA + M) * ‖t‖ ^ 3 := by ring
    have hsum_id : (∑ j ∈ Finset.range 3, c j * t ^ j) =
        ((P_A t) ^ 2 - (A t) ^ 2) + (B t - P_B t) - t ^ 3 * (2 * a₁ * a₂ + a₂ ^ 2 * t) +
          ((A t) ^ 2 - B t) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp only [c, P_A, P_B]
      norm_num
      ring
    rw [hsum_id, hk, add_zero]
    have htail_le : ‖t ^ 3 * (2 * a₁ * a₂ + a₂ ^ 2 * t)‖ ≤ CT * ‖t‖ ^ 3 := by
      rw [norm_mul, norm_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 3)
      have h_a := norm_add_le (2 * a₁ * a₂) (a₂ ^ 2 * t)
      have hm : ‖a₂ ^ 2 * t‖ ≤ ‖a₂ ^ 2‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) htk
      dsimp only [CT]
      linarith
    have hsub := norm_sub_le
      (((P_A t) ^ 2 - (A t) ^ 2) + (B t - P_B t)) (t ^ 3 * (2 * a₁ * a₂ + a₂ ^ 2 * t))
    have hadd := norm_add_le ((P_A t) ^ 2 - (A t) ^ 2) (B t - P_B t)
    rw [norm_sub_rev (P_A t ^ 2) (A t ^ 2)] at hadd
    dsimp only [M_tot]
    linarith
  have hc0 := ultrametric_poly_coeff_zero hq0 hq1 2 c
    (fun t ↦ -(∑ j ∈ Finset.range 3, c j * t ^ j)) M_tot
    (Filter.Eventually.of_forall fun _ ↦ add_neg_cancel _)
    (by filter_upwards [hbound] with k hk; rwa [norm_neg])
  exact ⟨by simpa [c] using hc0 0 (by omega),
    by simpa [c] using hc0 1 (by omega),
    by simpa [c] using hc0 2 (by omega)⟩

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
/-- Degree-6 `A_t ^ 2 - B_t = 0` coefficient extraction along `t = q ^ k`. -/
theorem ultrametric_sq_sub_deg6_coeff_zero {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₀ b₁ b₂ b₃ b₄ b₅ b₆ : K) (A B : K → K) (M : ℝ) (hM : 0 ≤ M)
    (heq : ∀ᶠ k : ℕ in atTop, (A (q ^ k)) ^ 2 - B (q ^ k) = 0)
    (hA : ∀ᶠ k : ℕ in atTop,
      ‖A (q ^ k) - (a₀ + a₁ * (q ^ k) + a₂ * (q ^ k) ^ 2 + a₃ * (q ^ k) ^ 3 +
        a₄ * (q ^ k) ^ 4 + a₅ * (q ^ k) ^ 5 + a₆ * (q ^ k) ^ 6)‖ ≤ M * ‖q ^ k‖ ^ 7)
    (hB : ∀ᶠ k : ℕ in atTop,
      ‖B (q ^ k) - (b₀ + b₁ * (q ^ k) + b₂ * (q ^ k) ^ 2 + b₃ * (q ^ k) ^ 3 +
        b₄ * (q ^ k) ^ 4 + b₅ * (q ^ k) ^ 5 + b₆ * (q ^ k) ^ 6)‖ ≤ M * ‖q ^ k‖ ^ 7) :
    (a₂ ^ 2 + 2 * a₁ * a₃ + 2 * a₀ * a₄) - b₄ = 0 ∧
      (2 * a₂ * a₃ + 2 * a₁ * a₄ + 2 * a₀ * a₅) - b₅ = 0 ∧
      (a₃ ^ 2 + 2 * a₂ * a₄ + 2 * a₁ * a₅ + 2 * a₀ * a₆) - b₆ = 0 := by
  have hnorm2_le : ‖(2 : K)‖ ≤ 2 := by
    simpa only [one_add_one_eq_two, norm_one] using norm_add_le (1 : K) 1
  let P_A : K → K := fun t ↦
    a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4 + a₅ * t ^ 5 + a₆ * t ^ 6
  let P_B : K → K := fun t ↦
    b₀ + b₁ * t + b₂ * t ^ 2 + b₃ * t ^ 3 + b₄ * t ^ 4 + b₅ * t ^ 5 + b₆ * t ^ 6
  let c : ℕ → K := fun j ↦
    if j = 0 then a₀ ^ 2 - b₀
    else if j = 1 then 2 * a₀ * a₁ - b₁
    else if j = 2 then (a₁ ^ 2 + 2 * a₀ * a₂) - b₂
    else if j = 3 then (2 * a₁ * a₂ + 2 * a₀ * a₃) - b₃
    else if j = 4 then (a₂ ^ 2 + 2 * a₁ * a₃ + 2 * a₀ * a₄) - b₄
    else if j = 5 then (2 * a₂ * a₃ + 2 * a₁ * a₄ + 2 * a₀ * a₅) - b₅
    else if j = 6 then (a₃ ^ 2 + 2 * a₂ * a₄ + 2 * a₁ * a₅ + 2 * a₀ * a₆) - b₆
    else 0
  let t7 : K := 2 * a₃ * a₄ + 2 * a₂ * a₅ + 2 * a₁ * a₆
  let t8 : K := a₄ ^ 2 + 2 * a₃ * a₅ + 2 * a₂ * a₆
  let t9 : K := 2 * a₄ * a₅ + 2 * a₃ * a₆
  let t10 : K := a₅ ^ 2 + 2 * a₄ * a₆
  let t11 : K := 2 * a₅ * a₆
  let t12 : K := a₆ ^ 2
  let CA : ℝ := ‖a₀‖ + ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ + ‖a₆‖
  let CT : ℝ := ‖t7‖ + ‖t8‖ + ‖t9‖ + ‖t10‖ + ‖t11‖ + ‖t12‖
  let M_tot : ℝ := M * (2 * CA + M) + M + CT
  have hpow_lt1 : ∀ᶠ k : ℕ in atTop, ‖q ^ k‖ ≤ 1 := by
    filter_upwards [Filter.eventually_ge_atTop 0] with k _
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq1.le
  have hbound : ∀ᶠ k : ℕ in atTop,
      ‖∑ j ∈ Finset.range 7, c j * (q ^ k) ^ j‖ ≤ M_tot * ‖q ^ k‖ ^ 7 := by
    filter_upwards [heq, hA, hB, hpow_lt1] with k hk hAk hBk htk
    set t := q ^ k
    have htpow : ∀ m : ℕ, ‖t ^ m‖ ≤ 1 := fun m ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg t) htk
    have hPA_le : ‖P_A t‖ ≤ CA := by
      dsimp only [P_A, CA]
      have h1 : ∀ x y : K, ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le
      have hm : ∀ (w : K) (m : ℕ), ‖w * t ^ m‖ ≤ ‖w‖ := fun w m ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg w) (htpow m)
      have hma1 : ‖a₁ * t‖ ≤ ‖a₁‖ := by simpa only [pow_one] using hm a₁ 1
      linarith [h1 (a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4 + a₅ * t ^ 5) (a₆ * t ^ 6),
        h1 (a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4) (a₅ * t ^ 5),
        h1 (a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3) (a₄ * t ^ 4),
        h1 (a₀ + a₁ * t + a₂ * t ^ 2) (a₃ * t ^ 3),
        h1 (a₀ + a₁ * t) (a₂ * t ^ 2),
        h1 a₀ (a₁ * t),
        hma1, hm a₂ 2, hm a₃ 3, hm a₄ 4, hm a₅ 5, hm a₆ 6]
    have hAt_add : ‖A t + P_A t‖ ≤ 2 * CA + M := by
      have hsplit : A t + P_A t = (A t - P_A t) + 2 * P_A t := by ring
      rw [hsplit]
      have hadd := norm_add_le (A t - P_A t) (2 * P_A t)
      have h2P : ‖(2 : K) * P_A t‖ ≤ 2 * CA := by
        rw [norm_mul]
        exact mul_le_mul hnorm2_le hPA_le (norm_nonneg _) (by norm_num)
      have hMt : M * ‖t‖ ^ 7 ≤ M :=
        mul_le_of_le_one_right hM (pow_le_one₀ (norm_nonneg t) htk)
      linarith
    have hsq_diff : ‖(A t) ^ 2 - (P_A t) ^ 2‖ ≤ M * (2 * CA + M) * ‖t‖ ^ 7 := by
      have hfac : (A t) ^ 2 - (P_A t) ^ 2 = (A t - P_A t) * (A t + P_A t) := by ring
      rw [hfac, norm_mul]
      calc ‖A t - P_A t‖ * ‖A t + P_A t‖
          ≤ (M * ‖t‖ ^ 7) * (2 * CA + M) :=
            mul_le_mul hAk hAt_add (norm_nonneg _) (mul_nonneg hM (pow_nonneg (norm_nonneg t) 7))
        _ = M * (2 * CA + M) * ‖t‖ ^ 7 := by ring
    have hsum_id : (∑ j ∈ Finset.range 7, c j * t ^ j) =
        ((P_A t) ^ 2 - (A t) ^ 2) + (B t - P_B t) -
          t ^ 7 * (t7 + t8 * t + t9 * t ^ 2 + t10 * t ^ 3 + t11 * t ^ 4 + t12 * t ^ 5) +
          ((A t) ^ 2 - B t) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp only [c, P_A, P_B, t7, t8, t9, t10, t11, t12]
      norm_num
      ring
    rw [hsum_id, hk, add_zero]
    have htail_le :
        ‖t ^ 7 * (t7 + t8 * t + t9 * t ^ 2 + t10 * t ^ 3 + t11 * t ^ 4 + t12 * t ^ 5)‖ ≤
          CT * ‖t‖ ^ 7 := by
      rw [norm_mul, norm_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 7)
      dsimp only [CT]
      have h1 : ∀ x y : K, ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le
      have hm : ∀ (w : K) (m : ℕ), ‖w * t ^ m‖ ≤ ‖w‖ := fun w m ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg w) (htpow m)
      have hm1 : ‖t8 * t‖ ≤ ‖t8‖ := by simpa only [pow_one] using hm t8 1
      linarith [h1 (t7 + t8 * t + t9 * t ^ 2 + t10 * t ^ 3 + t11 * t ^ 4) (t12 * t ^ 5),
        h1 (t7 + t8 * t + t9 * t ^ 2 + t10 * t ^ 3) (t11 * t ^ 4),
        h1 (t7 + t8 * t + t9 * t ^ 2) (t10 * t ^ 3),
        h1 (t7 + t8 * t) (t9 * t ^ 2),
        h1 t7 (t8 * t),
        hm1, hm t9 2, hm t10 3, hm t11 4, hm t12 5]
    have hsub := norm_sub_le
      (((P_A t) ^ 2 - (A t) ^ 2) + (B t - P_B t))
      (t ^ 7 * (t7 + t8 * t + t9 * t ^ 2 + t10 * t ^ 3 + t11 * t ^ 4 + t12 * t ^ 5))
    have hadd := norm_add_le ((P_A t) ^ 2 - (A t) ^ 2) (B t - P_B t)
    rw [norm_sub_rev (P_A t ^ 2) (A t ^ 2)] at hadd
    dsimp only [M_tot]
    linarith
  have hc0 := ultrametric_poly_coeff_zero hq0 hq1 6 c
    (fun t ↦ -(∑ j ∈ Finset.range 7, c j * t ^ j)) M_tot
    (Filter.Eventually.of_forall fun _ ↦ add_neg_cancel _)
    (by filter_upwards [hbound] with k hk; rwa [norm_neg])
  exact ⟨by simpa [c] using hc0 4 (by omega),
    by simpa [c] using hc0 5 (by omega),
    by simpa [c] using hc0 6 (by omega)⟩

omit [CompleteSpace K] [CharZero K] in
/-- Openness of `Kˣ \ q^ℤ` under multiplicative `(1 + T)`-perturbations (`‖T‖ ≤ η`). -/
theorem exists_mul_one_add_not_pow {u q : K} (hq1 : ‖q‖ < 1)
    (hu0 : u ≠ 0) (hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1) :
    ∃ η > (0 : ℝ), ∀ {T : K}, ‖T‖ ≤ η → ∀ m : ℤ, q ^ m * (u * (1 + T)) ≠ 1 := by
  obtain ⟨_, C₁, hC₁, hb₁⟩ := eventually_norm_tateZetaKernel_shift_le (w := u) hq1
  obtain ⟨_, C₂, hC₂, hb₂⟩ := eventually_norm_tateZetaKernel_shift_le (w := u⁻¹) hq1
  let B : ℝ := max (max C₁ C₂) (max 1 ‖tateZetaKernel u‖)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one
    ((le_max_left 1 _).trans (le_max_right _ _))
  refine ⟨1 / (2 * (B + 1)), by positivity, fun {T} hT m hm ↦ ?_⟩
  have hT_lt1 : ‖T‖ < 1 :=
    hT.trans_lt (by rw [div_lt_one (by positivity)]; linarith)
  rcases m with k | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast] at hm
    have hqk_ne : (1 : K) - q ^ k * u ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (by simpa only [zpow_natCast] using hu_not_pow k))
    have hw_le : ‖tateZetaKernel (q ^ k * u)‖ ≤ B := by
      cases k with
      | zero =>
        simpa only [pow_zero, one_mul] using
          (le_max_right 1 ‖tateZetaKernel u‖).trans (le_max_right _ _)
      | succ n =>
        have hbn := (hb₁ (n + 1) (by omega)).1
        have hC₁_nn : 0 ≤ C₁ := zero_le_one.trans hC₁
        have hleC₁ : ‖tateZetaKernel (q ^ (n + 1) * u)‖ ≤ C₁ :=
          hbn.trans (mul_le_of_le_one_right hC₁_nn (pow_le_one₀ (norm_nonneg q) hq1.le))
        exact hleC₁.trans ((le_max_left C₁ C₂).trans (le_max_left _ _))
    have hrel : (1 : K) - tateZetaKernel (q ^ k * u) * T =
        (1 - q ^ k * (u * (1 + T))) / (1 - q ^ k * u) := by
      unfold tateZetaKernel
      rw [div_mul_eq_mul_div, one_sub_div hqk_ne]
      congr 1; ring
    have hlt : ‖tateZetaKernel (q ^ k * u) * T‖ < 1 := by
      rw [norm_mul]
      calc ‖tateZetaKernel (q ^ k * u)‖ * ‖T‖
          ≤ B * (1 / (2 * (B + 1))) := mul_le_mul hw_le hT (norm_nonneg T) hB_pos.le
        _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
    have hne0 : (1 : K) - tateZetaKernel (q ^ k * u) * T ≠ 0 := fun h0 ↦
      zero_ne_one (by have hn := norm_one_sub_eq_one_of_lt_one hlt; rwa [h0, norm_zero] at hn)
    apply hne0; rw [hrel, hm, sub_self, zero_div]
  · rw [zpow_negSucc] at hm
    have hqn_inv_ne : (1 : K) - q ^ (n + 1) * u⁻¹ ≠ 0 := by
      intro h0
      apply hu_not_pow (Int.negSucc n)
      have h1 : q ^ (n + 1) = u := (mul_inv_eq_one₀ hu0).mp (sub_eq_zero.mp h0).symm
      rw [zpow_negSucc, h1, inv_mul_cancel₀ hu0]
    have hw_le : ‖tateZetaKernel (q ^ (n + 1) * u⁻¹)‖ ≤ B := by
      have hbn := (hb₂ (n + 1) (by omega)).1
      have hC₂_nn : 0 ≤ C₂ := zero_le_one.trans hC₂
      have hleC₂ : ‖tateZetaKernel (q ^ (n + 1) * u⁻¹)‖ ≤ C₂ :=
        hbn.trans (mul_le_of_le_one_right hC₂_nn (pow_le_one₀ (norm_nonneg q) hq1.le))
      exact hleC₂.trans ((le_max_right C₁ C₂).trans (le_max_left _ _))
    have h1pT_eq : (1 : K) + T = q ^ (n + 1) * u⁻¹ := by
      have hqn_ne : q ^ (n + 1) ≠ 0 := fun h0 ↦ by
        rw [h0, inv_zero, zero_mul] at hm; exact zero_ne_one hm
      apply mul_left_cancel₀ hu0
      apply mul_left_cancel₀ (inv_ne_zero hqn_ne)
      calc (q ^ (n + 1))⁻¹ * (u * (1 + T))
          = 1 := hm
        _ = ((q ^ (n + 1))⁻¹ * q ^ (n + 1)) * (u * u⁻¹) := by
            rw [inv_mul_cancel₀ hqn_ne, mul_inv_cancel₀ hu0, one_mul]
        _ = (q ^ (n + 1))⁻¹ * (u * (q ^ (n + 1) * u⁻¹)) := by ring
    have hrel : (1 : K) + (tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) * T =
        ((1 + T) - q ^ (n + 1) * u⁻¹) / (1 - q ^ (n + 1) * u⁻¹) := by
      unfold tateZetaKernel
      rw [add_mul, one_mul, div_mul_eq_mul_div, div_add' _ _ _ hqn_inv_ne,
        add_div' _ _ _ hqn_inv_ne]
      congr 1
      ring
    have hlt : ‖(tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) * T‖ < 1 := by
      rw [norm_mul]
      have hw1 : ‖tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1‖ ≤ B + 1 :=
        (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      calc ‖tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1‖ * ‖T‖
          ≤ (B + 1) * (1 / (2 * (B + 1))) := mul_le_mul hw1 hT (norm_nonneg T) (by positivity)
        _ = 1 / 2 := by field_simp [show B + 1 ≠ 0 by positivity]
        _ < 1 := by norm_num
    have hne0 : (1 : K) + (tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) * T ≠ 0 := fun h0 ↦
      zero_ne_one (by
        have hn1 : ‖(1 : K) + (tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) * T‖ = 1 := by
          simpa only [sub_neg_eq_add] using (norm_one_sub_eq_one_of_lt_one (v := -((tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) * T)) (by simpa only [norm_neg] using hlt))
        rwa [h0, norm_zero] at hn1)
    apply hne0; rw [hrel, h1pT_eq, sub_self, zero_div]

/-- **Simultaneous Extraction of `tateC 3 u q` and the Pointwise Short Weierstrass Cubic Equation
`y_s(u, q)² = x_s(u, q)³ + A_short(q) x_s(u, q) + B_short(q)`**:
Proved purely algebraically along the two discrete deformations `(u, 1 + q^k)` and
`(u (1 + q^k), 1 + q^k)` (`k → ∞`) with zero `s → 0` double limits and zero calculus. -/
theorem tateC_three_and_shortY_sq_eq_cubic {u q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu0 : u ≠ 0) (hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1) :
    tateC 3 u q =
        2 * tateS 1 q / 3 - 5 * tateS 3 q / 3 + tateShortX u q ^ 2 +
          tateShortX u q / 3 - tateShortY u q - 5 / 144 ∧
      tateShortY u q ^ 2 =
        tateShortX u q ^ 3 + tateShortA q * tateShortX u q + tateShortB q := by
  have hq_ne0 : q ≠ 0 := norm_pos_iff.mp hq0
  obtain ⟨δ, M, hδ_pos, hδ_half, hM_pos, happrox_u⟩ :=
    tateZeta_and_tateShortX_mul_one_add_approx hq0 hq1 hu0 hu_not_pow
  -- Eventually `‖q ^ k‖ ≤ δ / 3` so both `t = q ^ k` and `T₂ = 2 t + t²` have norm `≤ δ ≤ 1/2`
  -- and `1 + t`, `u * (1 + t)`, `u * (1 + t) ^ 2` avoid `q ^ ℤ`.
  have hpow_tend : Tendsto (fun k : ℕ ↦ ‖q‖ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1
  have hev_small : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ ‖q ^ k‖ < δ / 3 ∧ ‖q ^ k‖ < 1 - ‖q‖ := by
    have h1 : ∀ᶠ k : ℕ in atTop, ‖q‖ ^ k < δ / 3 :=
      hpow_tend.eventually (gt_mem_nhds (by positivity))
    have h2 : ∀ᶠ k : ℕ in atTop, ‖q‖ ^ k < 1 - ‖q‖ :=
      hpow_tend.eventually (gt_mem_nhds (sub_pos.mpr hq1))
    filter_upwards [Filter.eventually_ge_atTop 1, h1, h2] with k hk1 hkδ hkq
    rw [← norm_pow] at hkδ hkq
    exact ⟨hk1, hkδ, hkq⟩
  -- Helper: if `0 < ‖t‖ < 1 - ‖q‖`, then `1 + t ∉ q ^ ℤ`.
  have h1pt_not_pow : ∀ {t : K}, t ≠ 0 → ‖t‖ < 1 - ‖q‖ → ∀ m : ℤ, q ^ m * (1 + t) ≠ 1 := by
    intro t ht0 ht_gap m hm
    have hlt1 : ‖t‖ < 1 := ht_gap.trans (by linarith [norm_nonneg q])
    have hnorm1 : ‖(1 : K) + t‖ = 1 := (by simpa only [sub_neg_eq_add] using (norm_one_sub_eq_one_of_lt_one (v := -t) (by simpa only [norm_neg] using hlt1)))
    have hqm_norm : ‖q ^ m‖ = 1 := by
      have hn := congrArg norm hm
      rwa [norm_mul, hnorm1, mul_one, norm_one] at hn
    have hm0 : m = 0 := by
      rcases m with k | n
      · cases k with
        | zero => rfl
        | succ k' =>
          rw [Int.ofNat_eq_natCast, zpow_natCast, norm_pow,
            pow_eq_one_iff_of_nonneg (norm_nonneg q) (Nat.succ_ne_zero k')] at hqm_norm
          exact (hq1.ne hqm_norm).elim
      · rw [zpow_negSucc, norm_inv, norm_pow, inv_eq_one,
          pow_eq_one_iff_of_nonneg (norm_nonneg q) (Nat.succ_ne_zero n)] at hqm_norm
        exact (hq1.ne hqm_norm).elim
    rw [hm0, zpow_zero, one_mul] at hm
    exact ht0 (add_left_cancel (hm.trans (add_zero 1).symm))
  obtain ⟨η, hη_pos, hu_shift⟩ := exists_mul_one_add_not_pow hq1 hu0 hu_not_pow
  have hev_η : ∀ᶠ k : ℕ in atTop, ‖q ^ k‖ < η / 3 := by
    have h1 : ∀ᶠ k : ℕ in atTop, ‖q‖ ^ k < η / 3 :=
      hpow_tend.eventually (gt_mem_nhds (by positivity))
    filter_upwards [h1] with k hk
    rwa [← norm_pow] at hk
  set C₁ := tateC 1 u q
  set C₂ := tateC 2 u q
  set C₃ := tateC 3 u q
  set C₄ := tateC 4 u q
  set C₅ := tateC 5 u q
  set D₁ := tateD 1 u q
  set D₂ := tateD 2 u q
  set D₃ := tateD 3 u q
  set D₄ := tateD 4 u q
  set s₁ := tateS 1 q
  set s₃ := tateS 3 q
  set s₅ := tateS 5 q
  set xs := tateShortX u q
  set ys := tateShortY u q
  -- Equation 1: `(u, 1 + t)` multiplied by `t` / `t²`:
  let A₁ : K → K := fun t ↦ t * (tateZeta u q + tateZeta (1 + t) q - tateZeta (u * (1 + t)) q)
  let B₁ : K → K := fun t ↦
    t ^ 2 * (tateShortX u q + tateShortX (1 + t) q + tateShortX (u * (1 + t)) q)
  have hEq1 : ∀ᶠ k : ℕ in atTop, (A₁ (q ^ k)) ^ 2 - B₁ (q ^ k) = 0 := by
    filter_upwards [hev_small, hev_η] with k ⟨_, hkδ, hkq⟩ hkη
    set t := q ^ k
    have ht_ne0 : t ≠ 0 := pow_ne_zero k hq_ne0
    have ht_lt1 : ‖t‖ < 1 := hkq.trans (by linarith [norm_nonneg q])
    have h1pt_ne0 : (1 : K) + t ≠ 0 := fun h0 ↦
      zero_ne_one (by
        have hn : ‖(1 : K) + t‖ = 1 := by
          simpa only [sub_neg_eq_add] using (norm_one_sub_eq_one_of_lt_one (v := -t) (by simpa only [norm_neg] using ht_lt1))
        rwa [h0, norm_zero] at hn)
    have hsq := tateZeta_add_sub_sq hq0 hq1 hu0 h1pt_ne0 hu_not_pow
      (h1pt_not_pow ht_ne0 hkq) (hu_shift (by linarith))
    dsimp only [A₁, B₁]
    linear_combination t ^ 2 * hsq
  have hA1_approx : ∀ᶠ k : ℕ in atTop,
      ‖A₁ (q ^ k) - ((-1 : K) + (-1 / 2 : K) * (q ^ k) + (2 * s₁ - C₁) * (q ^ k) ^ 2 +
        (-s₁ - C₂) * (q ^ k) ^ 3 + ((s₃ + 2 * s₁) / 3 - C₃) * (q ^ k) ^ 4 +
        (-(s₃ + s₁) / 2 - C₄) * (q ^ k) ^ 5 +
        (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5 - C₅) * (q ^ k) ^ 6)‖ ≤
        (1 + M) * ‖q ^ k‖ ^ 7 := by
    filter_upwards [hev_small] with k ⟨_, hkδ, _⟩
    set t := q ^ k
    have ht_ne0 : t ≠ 0 := pow_ne_zero k hq_ne0
    have ht_δ : ‖t‖ ≤ δ := by linarith
    have ht_half : ‖t‖ ≤ 1 / 2 := ht_δ.trans hδ_half
    have hZ1 := (tateZeta_and_tateShortX_one_add_approx hq1 ht_ne0 ht_half).1
    have hZu := (happrox_u ht_δ).1
    have hid : A₁ t - ((-1 : K) + (-1 / 2 : K) * t + (2 * s₁ - C₁) * t ^ 2 +
        (-s₁ - C₂) * t ^ 3 + ((s₃ + 2 * s₁) / 3 - C₃) * t ^ 4 +
        (-(s₃ + s₁) / 2 - C₄) * t ^ 5 +
        (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5 - C₅) * t ^ 6) =
        (t * tateZeta (1 + t) q -
          (-1 - t / 2 + 2 * s₁ * t ^ 2 - s₁ * t ^ 3 + ((s₃ + 2 * s₁) / 3) * t ^ 4 -
            ((s₃ + s₁) / 2) * t ^ 5 + (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5) * t ^ 6)) -
        t * (tateZeta (u * (1 + t)) q -
          (tateZeta u q + C₁ * t + C₂ * t ^ 2 + C₃ * t ^ 3 + C₄ * t ^ 4 + C₅ * t ^ 5)) := by
      dsimp only [A₁]; ring
    rw [hid]
    calc ‖_ - t * _‖
        ≤ ‖t * tateZeta (1 + t) q - _‖ + ‖t * (tateZeta (u * (1 + t)) q - _)‖ := norm_sub_le _ _
      _ ≤ ‖t‖ ^ 7 + ‖t‖ * (M * ‖t‖ ^ 6) := by
          gcongr
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hZu (norm_nonneg t)
      _ = (1 + M) * ‖t‖ ^ 7 := by ring
  have hB1_approx : ∀ᶠ k : ℕ in atTop,
      ‖B₁ (q ^ k) - ((1 : K) + 1 * (q ^ k) + (2 * xs + 1 / 12) * (q ^ k) ^ 2 +
        D₁ * (q ^ k) ^ 3 + (D₂ + s₃) * (q ^ k) ^ 4 + (D₃ - s₃) * (q ^ k) ^ 5 +
        (D₄ + s₅ / 12 + 11 * s₃ / 12) * (q ^ k) ^ 6)‖ ≤
        (1 + M) * ‖q ^ k‖ ^ 7 := by
    filter_upwards [hev_small] with k ⟨_, hkδ, _⟩
    set t := q ^ k
    have ht_ne0 : t ≠ 0 := pow_ne_zero k hq_ne0
    have ht_δ : ‖t‖ ≤ δ := by linarith
    have ht_half : ‖t‖ ≤ 1 / 2 := ht_δ.trans hδ_half
    have hX1 := (tateZeta_and_tateShortX_one_add_approx hq1 ht_ne0 ht_half).2
    have hXu := (happrox_u ht_δ).2
    have hid : B₁ t - ((1 : K) + 1 * t + (2 * xs + 1 / 12) * t ^ 2 +
        D₁ * t ^ 3 + (D₂ + s₃) * t ^ 4 + (D₃ - s₃) * t ^ 5 +
        (D₄ + s₅ / 12 + 11 * s₃ / 12) * t ^ 6) =
        (t ^ 2 * tateShortX (1 + t) q -
          (1 + t + t ^ 2 / 12 + s₃ * t ^ 4 - s₃ * t ^ 5 +
            (s₅ / 12 + 11 * s₃ / 12) * t ^ 6)) +
        t ^ 2 * (tateShortX (u * (1 + t)) q -
          (xs + D₁ * t + D₂ * t ^ 2 + D₃ * t ^ 3 + D₄ * t ^ 4)) := by
      dsimp only [B₁, xs]; ring
    rw [hid]
    calc ‖_ + t ^ 2 * _‖
        ≤ ‖t ^ 2 * tateShortX (1 + t) q - _‖ + ‖t ^ 2 * (tateShortX (u * (1 + t)) q - _)‖ :=
          norm_add_le _ _
      _ ≤ ‖t‖ ^ 7 + ‖t‖ ^ 2 * (M * ‖t‖ ^ 5) := by
          gcongr
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left hXu (pow_nonneg (norm_nonneg t) 2)
      _ = (1 + M) * ‖t‖ ^ 7 := by ring
  obtain ⟨h1_4, h1_5, h1_6⟩ := ultrametric_sq_sub_deg6_coeff_zero hq0 hq1
    (-1) (-1 / 2) (2 * s₁ - C₁) (-s₁ - C₂) ((s₃ + 2 * s₁) / 3 - C₃)
    (-(s₃ + s₁) / 2 - C₄) (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5 - C₅)
    1 1 (2 * xs + 1 / 12) D₁ (D₂ + s₃) (D₃ - s₃) (D₄ + s₅ / 12 + 11 * s₃ / 12)
    A₁ B₁ (1 + M) (by positivity) hEq1 hA1_approx hB1_approx
  -- Equation 2: `(u * (1 + t), 1 + t)` multiplied by `t` / `t²`, using `T₂ = 2 * t + t²`:
  let A₂ : K → K := fun t ↦
    t * (tateZeta (u * (1 + t)) q + tateZeta (1 + t) q -
      tateZeta (u * (1 + (2 * t + t ^ 2))) q)
  let B₂ : K → K := fun t ↦
    t ^ 2 * (tateShortX (u * (1 + t)) q + tateShortX (1 + t) q +
      tateShortX (u * (1 + (2 * t + t ^ 2))) q)
  have hEq2 : ∀ᶠ k : ℕ in atTop, (A₂ (q ^ k)) ^ 2 - B₂ (q ^ k) = 0 := by
    filter_upwards [hev_small, hev_η] with k ⟨_, hkδ, hkq⟩ hkη
    set t := q ^ k
    have ht_ne0 : t ≠ 0 := pow_ne_zero k hq_ne0
    have ht_lt1 : ‖t‖ < 1 := hkq.trans (by linarith [norm_nonneg q])
    have h1pt_ne0 : (1 : K) + t ≠ 0 := fun h0 ↦
      zero_ne_one (by
        have hn : ‖(1 : K) + t‖ = 1 := by
          simpa only [sub_neg_eq_add] using (norm_one_sub_eq_one_of_lt_one (v := -t) (by simpa only [norm_neg] using ht_lt1))
        rwa [h0, norm_zero] at hn)
    have hT2_η : ‖(2 : K) * t + t ^ 2‖ ≤ η := by
      have ht2 : ‖t ^ 2‖ ≤ ‖t‖ := by
        rw [sq, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg t) ht_lt1.le
      have h2t : ‖(2 : K) * t‖ ≤ 2 * ‖t‖ := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          ((IsUltrametricDist.norm_natCast_le_one K 2).trans (by norm_num)) (norm_nonneg t)
      linarith [norm_add_le ((2 : K) * t) (t ^ 2)]
    have hprod_eq : (u * (1 + t)) * (1 + t) = u * (1 + (2 * t + t ^ 2)) := by ring
    have hsq := tateZeta_add_sub_sq hq0 hq1 (mul_ne_zero hu0 h1pt_ne0) h1pt_ne0
      (hu_shift (by linarith)) (h1pt_not_pow ht_ne0 hkq)
      (by rw [hprod_eq]; exact hu_shift hT2_η)
    rw [hprod_eq] at hsq
    dsimp only [A₂, B₂]
    linear_combination t ^ 2 * hsq
  let K_tailA : ℝ := ‖C₃‖ + 33 * ‖C₄‖ + 211 * ‖C₅‖
  let K_tailB : ℝ := 9 * ‖D₃‖ + 89 * ‖D₄‖
  let M₂ : ℝ := 1 + 65 * M + K_tailA + K_tailB
  have hA2_approx : ∀ᶠ k : ℕ in atTop,
      ‖A₂ (q ^ k) - ((-1 : K) + (-1 / 2 : K) * (q ^ k) + (2 * s₁ - C₁) * (q ^ k) ^ 2 +
        (-s₁ - C₁ - 3 * C₂) * (q ^ k) ^ 3 +
        ((s₃ + 2 * s₁) / 3 - 4 * C₂ - 7 * C₃) * (q ^ k) ^ 4 +
        (-(s₃ + s₁) / 2 - C₂ - 12 * C₃ - 15 * C₄) * (q ^ k) ^ 5 +
        (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5 - 6 * C₃ - 32 * C₄ - 31 * C₅) *
          (q ^ k) ^ 6)‖ ≤ M₂ * ‖q ^ k‖ ^ 7 := by
    filter_upwards [hev_small] with k ⟨_, hkδ, hkq⟩
    set t := q ^ k
    set T₂ := (2 : K) * t + t ^ 2
    have ht_ne0 : t ≠ 0 := pow_ne_zero k hq_ne0
    have ht_lt1 : ‖t‖ < 1 := hkq.trans (by linarith [norm_nonneg q])
    have ht_δ : ‖t‖ ≤ δ := by linarith
    have ht_half : ‖t‖ ≤ 1 / 2 := ht_δ.trans hδ_half
    have hT2_le_3t : ‖T₂‖ ≤ 2 * ‖t‖ := by
      dsimp only [T₂]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        calc ‖(2 : K)‖ * ‖t‖ ≤ 1 * ‖t‖ :=
              mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one K 2) (norm_nonneg t)
          _ ≤ 2 * ‖t‖ := by linarith [norm_nonneg t]
      · rw [norm_pow, sq]
        calc ‖t‖ * ‖t‖ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right ht_lt1.le (norm_nonneg t)
          _ ≤ 2 * ‖t‖ := by linarith [norm_nonneg t]
    have hT2_δ : ‖T₂‖ ≤ δ := hT2_le_3t.trans (by linarith)
    have hZ1 := (tateZeta_and_tateShortX_one_add_approx hq1 ht_ne0 ht_half).1
    have hZu := (happrox_u ht_δ).1
    have hZu2 := (happrox_u hT2_δ).1
    let remT : K := C₃ + C₄ * (24 + 8 * t + t ^ 2) +
      C₅ * (80 + 80 * t + 40 * t ^ 2 + 10 * t ^ 3 + t ^ 4)
    have hid : A₂ t - ((-1 : K) + (-1 / 2 : K) * t + (2 * s₁ - C₁) * t ^ 2 +
        (-s₁ - C₁ - 3 * C₂) * t ^ 3 +
        ((s₃ + 2 * s₁) / 3 - 4 * C₂ - 7 * C₃) * t ^ 4 +
        (-(s₃ + s₁) / 2 - C₂ - 12 * C₃ - 15 * C₄) * t ^ 5 +
        (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5 - 6 * C₃ - 32 * C₄ - 31 * C₅) * t ^ 6) =
        (t * tateZeta (1 + t) q -
          (-1 - t / 2 + 2 * s₁ * t ^ 2 - s₁ * t ^ 3 + ((s₃ + 2 * s₁) / 3) * t ^ 4 -
            ((s₃ + s₁) / 2) * t ^ 5 + (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5) * t ^ 6)) +
        t * (tateZeta (u * (1 + t)) q -
          (tateZeta u q + C₁ * t + C₂ * t ^ 2 + C₃ * t ^ 3 + C₄ * t ^ 4 + C₅ * t ^ 5)) -
        t * (tateZeta (u * (1 + T₂)) q -
          (tateZeta u q + C₁ * T₂ + C₂ * T₂ ^ 2 + C₃ * T₂ ^ 3 + C₄ * T₂ ^ 4 + C₅ * T₂ ^ 5)) -
        t ^ 7 * remT := by
      dsimp only [A₂, T₂, remT]; ring
    have hremT_le : ‖t ^ 7 * remT‖ ≤ K_tailA * ‖t‖ ^ 7 := by
      rw [norm_mul, norm_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 7)
      dsimp only [remT, K_tailA]
      have htpow : ∀ m : ℕ, ‖t ^ m‖ ≤ 1 := fun m ↦ by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg t) ht_lt1.le
      have hnat1 : ∀ m : ℕ, ‖(m : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K
      have hc4 : ‖(24 : K) + 8 * t + t ^ 2‖ ≤ 33 := by
        calc ‖(24 : K) + 8 * t + t ^ 2‖
            ≤ ‖(24 : K) + 8 * t‖ + ‖t ^ 2‖ := norm_add_le _ _
          _ ≤ ‖(24 : K)‖ + ‖(8 : K) * t‖ + 1 :=
              add_le_add (norm_add_le _ _) (htpow 2)
          _ ≤ 1 + 1 * 1 + 1 := by
              rw [norm_mul]
              exact add_le_add
                (add_le_add (hnat1 24)
                  (mul_le_mul (hnat1 8) ht_lt1.le (norm_nonneg t) zero_le_one))
                le_rfl
          _ ≤ 33 := by norm_num
      have hc5 : ‖(80 : K) + 80 * t + 40 * t ^ 2 + 10 * t ^ 3 + t ^ 4‖ ≤ 211 := by
        have h_a := norm_add_le ((80 : K) + 80 * t + 40 * t ^ 2 + 10 * t ^ 3) (t ^ 4)
        have h_b := norm_add_le ((80 : K) + 80 * t + 40 * t ^ 2) (10 * t ^ 3)
        have h_c := norm_add_le ((80 : K) + 80 * t) (40 * t ^ 2)
        have h_d := norm_add_le (80 : K) (80 * t)
        have hm80 : ‖(80 : K) * t‖ ≤ 1 := by
          rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg t) (hnat1 80)).trans ht_lt1.le
        have hm40 : ‖(40 : K) * t ^ 2‖ ≤ 1 := by
          rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hnat1 40)).trans (htpow 2)
        have hm10 : ‖(10 : K) * t ^ 3‖ ≤ 1 := by
          rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hnat1 10)).trans (htpow 3)
        have hm80_0 : ‖(80 : K)‖ ≤ 1 := hnat1 80
        linarith [htpow 4]
      calc ‖C₃ + C₄ * (24 + 8 * t + t ^ 2) +
              C₅ * (80 + 80 * t + 40 * t ^ 2 + 10 * t ^ 3 + t ^ 4)‖
          ≤ ‖C₃ + C₄ * (24 + 8 * t + t ^ 2)‖ +
              ‖C₅ * (80 + 80 * t + 40 * t ^ 2 + 10 * t ^ 3 + t ^ 4)‖ := norm_add_le _ _
        _ ≤ ‖C₃‖ + ‖C₄ * (24 + 8 * t + t ^ 2)‖ +
              ‖C₅ * (80 + 80 * t + 40 * t ^ 2 + 10 * t ^ 3 + t ^ 4)‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ‖C₃‖ + ‖C₄‖ * 33 + ‖C₅‖ * 211 := by
            rw [norm_mul, norm_mul]; gcongr
        _ = ‖C₃‖ + 33 * ‖C₄‖ + 211 * ‖C₅‖ := by ring
    have hZu2_t : ‖t * (tateZeta (u * (1 + T₂)) q -
        (tateZeta u q + C₁ * T₂ + C₂ * T₂ ^ 2 + C₃ * T₂ ^ 3 + C₄ * T₂ ^ 4 + C₅ * T₂ ^ 5))‖ ≤
        64 * M * ‖t‖ ^ 7 := by
      rw [norm_mul]
      calc ‖t‖ * ‖tateZeta (u * (1 + T₂)) q - _‖
          ≤ ‖t‖ * (M * ‖T₂‖ ^ 6) := mul_le_mul_of_nonneg_left hZu2 (norm_nonneg t)
        _ ≤ ‖t‖ * (M * (2 * ‖t‖) ^ 6) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hT2_le_3t 6) hM_pos.le)
              (norm_nonneg t)
        _ = 64 * M * ‖t‖ ^ 7 := by ring
    have hZu_t : ‖t * (tateZeta (u * (1 + t)) q -
        (tateZeta u q + C₁ * t + C₂ * t ^ 2 + C₃ * t ^ 3 + C₄ * t ^ 4 + C₅ * t ^ 5))‖ ≤
        M * ‖t‖ ^ 7 := by
      rw [norm_mul]
      calc ‖t‖ * ‖tateZeta (u * (1 + t)) q - _‖
          ≤ ‖t‖ * (M * ‖t‖ ^ 6) := mul_le_mul_of_nonneg_left hZu (norm_nonneg t)
        _ = M * ‖t‖ ^ 7 := by ring
    have hK_nonneg : 0 ≤ K_tailB * ‖t‖ ^ 7 :=
      mul_nonneg (by dsimp only [K_tailB]; positivity) (pow_nonneg (norm_nonneg t) 7)
    rw [hid]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_sub_le _ _) hremT_le).trans ?_
    refine (add_le_add (add_le_add (norm_add_le _ _) hZu2_t) le_rfl).trans ?_
    dsimp only [M₂, s₁, s₃, s₅] at hZ1 ⊢
    linarith
  have hB2_approx : ∀ᶠ k : ℕ in atTop,
      ‖B₂ (q ^ k) - ((1 : K) + 1 * (q ^ k) + (2 * xs + 1 / 12) * (q ^ k) ^ 2 +
        (3 * D₁) * (q ^ k) ^ 3 + (D₁ + 5 * D₂ + s₃) * (q ^ k) ^ 4 +
        (4 * D₂ + 9 * D₃ - s₃) * (q ^ k) ^ 5 +
        (D₂ + 12 * D₃ + 17 * D₄ + s₅ / 12 + 11 * s₃ / 12) * (q ^ k) ^ 6)‖ ≤
        M₂ * ‖q ^ k‖ ^ 7 := by
    filter_upwards [hev_small] with k ⟨_, hkδ, hkq⟩
    set t := q ^ k
    set T₂ := (2 : K) * t + t ^ 2
    have ht_ne0 : t ≠ 0 := pow_ne_zero k hq_ne0
    have ht_lt1 : ‖t‖ < 1 := hkq.trans (by linarith [norm_nonneg q])
    have ht_δ : ‖t‖ ≤ δ := by linarith
    have ht_half : ‖t‖ ≤ 1 / 2 := ht_δ.trans hδ_half
    have hT2_le_2t : ‖T₂‖ ≤ 2 * ‖t‖ := by
      dsimp only [T₂]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        calc ‖(2 : K)‖ * ‖t‖ ≤ 1 * ‖t‖ :=
              mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one K 2) (norm_nonneg t)
          _ ≤ 2 * ‖t‖ := by linarith [norm_nonneg t]
      · rw [norm_pow, sq]
        calc ‖t‖ * ‖t‖ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right ht_lt1.le (norm_nonneg t)
          _ ≤ 2 * ‖t‖ := by linarith [norm_nonneg t]
    have hT2_δ : ‖T₂‖ ≤ δ := hT2_le_2t.trans (by linarith)
    have hX1 := (tateZeta_and_tateShortX_one_add_approx hq1 ht_ne0 ht_half).2
    have hXu := (happrox_u ht_δ).2
    have hXu2 := (happrox_u hT2_δ).2
    let remX : K := D₃ * (6 + t) + D₄ * (32 + 24 * t + 8 * t ^ 2 + t ^ 3)
    have hid : B₂ t - ((1 : K) + 1 * t + (2 * xs + 1 / 12) * t ^ 2 +
        (3 * D₁) * t ^ 3 + (D₁ + 5 * D₂ + s₃) * t ^ 4 +
        (4 * D₂ + 9 * D₃ - s₃) * t ^ 5 +
        (D₂ + 12 * D₃ + 17 * D₄ + s₅ / 12 + 11 * s₃ / 12) * t ^ 6) =
        (t ^ 2 * tateShortX (1 + t) q -
          (1 + t + t ^ 2 / 12 + s₃ * t ^ 4 - s₃ * t ^ 5 +
            (s₅ / 12 + 11 * s₃ / 12) * t ^ 6)) +
        t ^ 2 * (tateShortX (u * (1 + t)) q -
          (xs + D₁ * t + D₂ * t ^ 2 + D₃ * t ^ 3 + D₄ * t ^ 4)) +
        t ^ 2 * (tateShortX (u * (1 + T₂)) q -
          (xs + D₁ * T₂ + D₂ * T₂ ^ 2 + D₃ * T₂ ^ 3 + D₄ * T₂ ^ 4)) +
        t ^ 7 * remX := by
      dsimp only [B₂, T₂, remX, xs]; ring
    have hremX_le : ‖t ^ 7 * remX‖ ≤ K_tailB * ‖t‖ ^ 7 := by
      rw [norm_mul, norm_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 7)
      dsimp only [remX, K_tailB]
      have htpow : ∀ m : ℕ, ‖t ^ m‖ ≤ 1 := fun m ↦ by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg t) ht_lt1.le
      have hnat1 : ∀ m : ℕ, ‖(m : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K
      have hd3 : ‖(6 : K) + t‖ ≤ 9 := by
        calc ‖(6 : K) + t‖ ≤ ‖(6 : K)‖ + ‖t‖ := norm_add_le _ _
          _ ≤ 1 + 1 := add_le_add (hnat1 6) ht_lt1.le
          _ ≤ 9 := by norm_num
      have hd4 : ‖(32 : K) + 24 * t + 8 * t ^ 2 + t ^ 3‖ ≤ 89 := by
        have h_a := norm_add_le ((32 : K) + 24 * t + 8 * t ^ 2) (t ^ 3)
        have h_b := norm_add_le ((32 : K) + 24 * t) (8 * t ^ 2)
        have h_c := norm_add_le (32 : K) (24 * t)
        have hm24 : ‖(24 : K) * t‖ ≤ 1 := by
          rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg t) (hnat1 24)).trans ht_lt1.le
        have hm8 : ‖(8 : K) * t ^ 2‖ ≤ 1 := by
          rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hnat1 8)).trans (htpow 2)
        have hm32 : ‖(32 : K)‖ ≤ 1 := hnat1 32
        linarith [htpow 3]
      calc ‖D₃ * (6 + t) + D₄ * (32 + 24 * t + 8 * t ^ 2 + t ^ 3)‖
          ≤ ‖D₃ * (6 + t)‖ + ‖D₄ * (32 + 24 * t + 8 * t ^ 2 + t ^ 3)‖ := norm_add_le _ _
        _ ≤ ‖D₃‖ * 9 + ‖D₄‖ * 89 := by rw [norm_mul, norm_mul]; gcongr
        _ = 9 * ‖D₃‖ + 89 * ‖D₄‖ := by ring
    have hXu2_t : ‖t ^ 2 * (tateShortX (u * (1 + T₂)) q -
        (xs + D₁ * T₂ + D₂ * T₂ ^ 2 + D₃ * T₂ ^ 3 + D₄ * T₂ ^ 4))‖ ≤
        32 * M * ‖t‖ ^ 7 := by
      rw [norm_mul, norm_pow]
      calc ‖t‖ ^ 2 * ‖tateShortX (u * (1 + T₂)) q - _‖
          ≤ ‖t‖ ^ 2 * (M * ‖T₂‖ ^ 5) :=
            mul_le_mul_of_nonneg_left hXu2 (pow_nonneg (norm_nonneg t) 2)
        _ ≤ ‖t‖ ^ 2 * (M * (2 * ‖t‖) ^ 5) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hT2_le_2t 5) hM_pos.le)
              (pow_nonneg (norm_nonneg t) 2)
        _ = 32 * M * ‖t‖ ^ 7 := by ring
    have hXu_t : ‖t ^ 2 * (tateShortX (u * (1 + t)) q -
        (xs + D₁ * t + D₂ * t ^ 2 + D₃ * t ^ 3 + D₄ * t ^ 4))‖ ≤ M * ‖t‖ ^ 7 := by
      rw [norm_mul, norm_pow]
      calc ‖t‖ ^ 2 * ‖tateShortX (u * (1 + t)) q - _‖
          ≤ ‖t‖ ^ 2 * (M * ‖t‖ ^ 5) :=
            mul_le_mul_of_nonneg_left hXu (pow_nonneg (norm_nonneg t) 2)
        _ = M * ‖t‖ ^ 7 := by ring
    have hKA_nonneg : 0 ≤ K_tailA * ‖t‖ ^ 7 :=
      mul_nonneg (by dsimp only [K_tailA]; positivity) (pow_nonneg (norm_nonneg t) 7)
    have hM_nonneg : 0 ≤ M * ‖t‖ ^ 7 :=
      mul_nonneg hM_pos.le (pow_nonneg (norm_nonneg t) 7)
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) hremX_le).trans ?_
    refine (add_le_add (add_le_add (norm_add_le _ _) hXu2_t) le_rfl).trans ?_
    dsimp only [M₂, s₃, s₅] at hX1 ⊢
    linarith
  obtain ⟨_, _, h2_6⟩ := ultrametric_sq_sub_deg6_coeff_zero hq0 hq1
    (-1) (-1 / 2) (2 * s₁ - C₁) (-s₁ - C₁ - 3 * C₂) ((s₃ + 2 * s₁) / 3 - 4 * C₂ - 7 * C₃)
    (-(s₃ + s₁) / 2 - C₂ - 12 * C₃ - 15 * C₄)
    (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5 - 6 * C₃ - 32 * C₄ - 31 * C₅)
    1 1 (2 * xs + 1 / 12) (3 * D₁) (D₁ + 5 * D₂ + s₃) (4 * D₂ + 9 * D₃ - s₃)
    (D₂ + 12 * D₃ + 17 * D₄ + s₅ / 12 + 11 * s₃ / 12)
    A₂ B₂ M₂ (by dsimp only [M₂, K_tailA, K_tailB]; positivity) hEq2 hA2_approx hB2_approx
  have hC1 : C₁ = xs + 2 * s₁ - 1 / 12 := tateC_one_eq hu0 hu_not_pow
  have hC2 : C₂ = ys - xs / 2 + 1 / 24 - s₁ := tateC_two_eq hu0 hu_not_pow
  have hD2 : D₂ = 3 * C₃ + 2 * C₂ := by dsimp [D₂, C₃, C₂, tateD]
  have hD3 : D₃ = 4 * C₄ + 3 * C₃ := by dsimp [D₃, C₄, C₃, tateD]
  have hD4 : D₄ = 5 * C₅ + 4 * C₄ := by dsimp [D₄, C₅, C₄, tateD]
  have hA_eq : tateShortA q = -5 * s₃ - 1 / 48 := tateShortA_eq
  have hB_eq : tateShortB q = -7 * s₅ / 12 + 1 / 864 := tateShortB_eq hq1
  rw [hD2, hC1, hC2] at h1_4
  simp only [hD2, hD3, hD4, hC1, hC2] at h1_5 h1_6 h2_6
  constructor
  · linear_combination -h1_4
  · rw [hA_eq, hB_eq]
    linear_combination -(xs + 2 / 3) * h1_4 - (21 / 4) * h1_5 - (23 / 4) * h1_6 + (3 / 4) * h2_6

theorem tateShortY_sq_eq_cubic {u q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu0 : u ≠ 0) (hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1) :
    tateShortY u q ^ 2 =
      tateShortX u q ^ 3 + tateShortA q * tateShortX u q + tateShortB q :=
  (tateC_three_and_shortY_sq_eq_cubic hq0 hq1 hu0 hu_not_pow).2

theorem tateShortCurve_nonsingular {u q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu0 : u ≠ 0) (hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1) :
    (shortWeierstrassCurve (tateShortA q) (tateShortB q)).toAffine.Nonsingular
      (tateShortX u q) (tateShortY u q) := by
  have : (shortWeierstrassCurve (tateShortA q) (tateShortB q)).IsElliptic :=
    shortTateCurve_isElliptic hq0 hq1
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
  dsimp [shortWeierstrassCurve]
  linear_combination tateShortY_sq_eq_cubic hq0 hq1 hu0 hu_not_pow

/-- **First and Second `t`-Taylor Identities of `(u₁ (1 + t), u₂)` (`tateZeta_shift_coeffs`)**:
Along `(u₁ (1 + q^k), u₂)` with `u₁, u₂, u₁ u₂ ∉ q^ℤ`, setting
`S₁₂ = tateZeta u₁ q + tateZeta u₂ q - tateZeta (u₁ * u₂) q`:
1. `S₁₂ * (tateShortX u₁ q - tateShortX (u₁ * u₂) q) = tateShortY u₁ q + tateShortY (u₁ * u₂) q`,
2. `-S₁₂ * (tateShortX u₁ q - tateShortX (u₁ * u₂) q - 2 * (tateShortY u₁ q - tateShortY (u₁ * u₂) q)) - 2 * (tateShortX u₁ q ^ 2 + tateShortX u₁ q * tateShortX (u₁ * u₂) q + tateShortX (u₁ * u₂) q ^ 2 + tateShortA q) + tateShortY u₁ q + tateShortY (u₁ * u₂) q = 0`. -/
theorem tateZeta_shift_coeffs {u₁ u₂ q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu₁0 : u₁ ≠ 0) (hu₂0 : u₂ ≠ 0)
    (hu₁ : ∀ m : ℤ, q ^ m * u₁ ≠ 1) (hu₂ : ∀ m : ℤ, q ^ m * u₂ ≠ 1)
    (hu₁₂ : ∀ m : ℤ, q ^ m * (u₁ * u₂) ≠ 1) :
    let S₁₂ := tateZeta u₁ q + tateZeta u₂ q - tateZeta (u₁ * u₂) q
    S₁₂ * (tateShortX u₁ q - tateShortX (u₁ * u₂) q) =
        tateShortY u₁ q + tateShortY (u₁ * u₂) q ∧
      -S₁₂ * (tateShortX u₁ q - tateShortX (u₁ * u₂) q -
          2 * (tateShortY u₁ q - tateShortY (u₁ * u₂) q)) -
        2 * (tateShortX u₁ q ^ 2 + tateShortX u₁ q * tateShortX (u₁ * u₂) q +
          tateShortX (u₁ * u₂) q ^ 2 + tateShortA q) +
        tateShortY u₁ q + tateShortY (u₁ * u₂) q = 0 := by
  dsimp only
  obtain ⟨δ₁, M₁, hδ₁_pos, _, hM₁_pos, hap₁⟩ :=
    tateZeta_and_tateShortX_mul_one_add_approx hq0 hq1 hu₁0 hu₁
  obtain ⟨δ₂, M₂, hδ₂_pos, _, hM₂_pos, hap₁₂⟩ :=
    tateZeta_and_tateShortX_mul_one_add_approx hq0 hq1 (mul_ne_zero hu₁0 hu₂0) hu₁₂
  obtain ⟨η₁, hη₁_pos, hsh₁⟩ := exists_mul_one_add_not_pow hq1 hu₁0 hu₁
  obtain ⟨η₂, hη₂_pos, hsh₁₂⟩ :=
    exists_mul_one_add_not_pow hq1 (mul_ne_zero hu₁0 hu₂0) hu₁₂
  let δ := min (min δ₁ δ₂) (min η₁ (min η₂ (1 / 2)))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    exact lt_min (lt_min hδ₁_pos hδ₂_pos) (lt_min hη₁_pos (lt_min hη₂_pos (by norm_num)))
  have hev : ∀ᶠ k : ℕ in atTop, ‖q ^ k‖ < δ := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).eventually
      (gt_mem_nhds hδ_pos)
    filter_upwards [ht] with k hk; rwa [← norm_pow] at hk
  set S₁₂ := tateZeta u₁ q + tateZeta u₂ q - tateZeta (u₁ * u₂) q
  let A : K → K := fun t ↦
    tateZeta (u₁ * (1 + t)) q + tateZeta u₂ q - tateZeta ((u₁ * u₂) * (1 + t)) q
  let B : K → K := fun t ↦
    tateShortX (u₁ * (1 + t)) q + tateShortX u₂ q + tateShortX ((u₁ * u₂) * (1 + t)) q
  have hEq : ∀ᶠ k : ℕ in atTop, (A (q ^ k)) ^ 2 - B (q ^ k) = 0 := by
    filter_upwards [hev] with k hk
    set t := q ^ k
    have ht_half : ‖t‖ < 1 / 2 := hk.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    have ht_lt1 : ‖t‖ < 1 := ht_half.trans (by norm_num)
    have h1pt_ne0 : (1 : K) + t ≠ 0 := fun h0 ↦
      zero_ne_one (by
        have hn : ‖(1 : K) + t‖ = 1 := by
          simpa only [sub_neg_eq_add] using (norm_one_sub_eq_one_of_lt_one (v := -t) (by simpa only [norm_neg] using ht_lt1))
        rwa [h0, norm_zero] at hn)
    have hη₁_le : ‖t‖ ≤ η₁ := hk.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hη₂_le : ‖t‖ ≤ η₂ := hk.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    have hprod_eq : (u₁ * (1 + t)) * u₂ = (u₁ * u₂) * (1 + t) := by ring
    have hsq := tateZeta_add_sub_sq hq0 hq1 (mul_ne_zero hu₁0 h1pt_ne0) hu₂0
      (hsh₁ hη₁_le) hu₂ (by rw [hprod_eq]; exact hsh₁₂ hη₂_le)
    rw [hprod_eq] at hsq
    dsimp only [A, B]
    linear_combination hsq
  let KZ : ℝ := M₁ + M₂ + ‖tateC 3 u₁ q‖ + ‖tateC 4 u₁ q‖ + ‖tateC 5 u₁ q‖ +
    ‖tateC 3 (u₁ * u₂) q‖ + ‖tateC 4 (u₁ * u₂) q‖ + ‖tateC 5 (u₁ * u₂) q‖
  let KX : ℝ := M₁ + M₂ + ‖tateD 3 u₁ q‖ + ‖tateD 4 u₁ q‖ +
    ‖tateD 3 (u₁ * u₂) q‖ + ‖tateD 4 (u₁ * u₂) q‖
  let M_tot : ℝ := KZ + KX
  have hdeg2_Z : ∀ {w t : K} {Mw : ℝ}, 0 ≤ Mw → ‖t‖ ≤ 1 →
      ‖tateZeta (w * (1 + t)) q -
        (tateZeta w q + tateC 1 w q * t + tateC 2 w q * t ^ 2 + tateC 3 w q * t ^ 3 +
          tateC 4 w q * t ^ 4 + tateC 5 w q * t ^ 5)‖ ≤ Mw * ‖t‖ ^ 6 →
      ‖tateZeta (w * (1 + t)) q -
        (tateZeta w q + tateC 1 w q * t + tateC 2 w q * t ^ 2)‖ ≤
        (Mw + ‖tateC 3 w q‖ + ‖tateC 4 w q‖ + ‖tateC 5 w q‖) * ‖t‖ ^ 3 := by
    intro w t Mw hMw ht1 h6
    have hid : tateZeta (w * (1 + t)) q -
        (tateZeta w q + tateC 1 w q * t + tateC 2 w q * t ^ 2) =
        (tateZeta (w * (1 + t)) q -
          (tateZeta w q + tateC 1 w q * t + tateC 2 w q * t ^ 2 + tateC 3 w q * t ^ 3 +
            tateC 4 w q * t ^ 4 + tateC 5 w q * t ^ 5)) +
        t ^ 3 * (tateC 3 w q + tateC 4 w q * t + tateC 5 w q * t ^ 2) := by ring
    rw [hid]
    have ht_p : ∀ m : ℕ, ‖t‖ ^ m ≤ 1 := fun m ↦ pow_le_one₀ (norm_nonneg t) ht1
    have h6_3 : Mw * ‖t‖ ^ 6 ≤ Mw * ‖t‖ ^ 3 := by
      calc Mw * ‖t‖ ^ 6 = Mw * ‖t‖ ^ 3 * ‖t‖ ^ 3 := by ring
        _ ≤ Mw * ‖t‖ ^ 3 * 1 :=
            mul_le_mul_of_nonneg_left (ht_p 3) (mul_nonneg hMw (pow_nonneg (norm_nonneg t) 3))
        _ = Mw * ‖t‖ ^ 3 := mul_one _
    have htail : ‖t ^ 3 * (tateC 3 w q + tateC 4 w q * t + tateC 5 w q * t ^ 2)‖ ≤
        (‖tateC 3 w q‖ + ‖tateC 4 w q‖ + ‖tateC 5 w q‖) * ‖t‖ ^ 3 := by
      rw [norm_mul, norm_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 3)
      have h_a := norm_add_le (tateC 3 w q + tateC 4 w q * t) (tateC 5 w q * t ^ 2)
      have h_b := norm_add_le (tateC 3 w q) (tateC 4 w q * t)
      have hm4 : ‖tateC 4 w q * t‖ ≤ ‖tateC 4 w q‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht1
      have hm5 : ‖tateC 5 w q * t ^ 2‖ ≤ ‖tateC 5 w q‖ := by
        rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _) (ht_p 2)
      linarith
    calc ‖_ + t ^ 3 * _‖
        ≤ ‖tateZeta (w * (1 + t)) q - _‖ + ‖t ^ 3 * _‖ := norm_add_le _ _
      _ ≤ Mw * ‖t‖ ^ 3 + (‖tateC 3 w q‖ + ‖tateC 4 w q‖ + ‖tateC 5 w q‖) * ‖t‖ ^ 3 :=
          add_le_add (h6.trans h6_3) htail
      _ = (Mw + ‖tateC 3 w q‖ + ‖tateC 4 w q‖ + ‖tateC 5 w q‖) * ‖t‖ ^ 3 := by ring
  have hdeg2_X : ∀ {w t : K} {Mw : ℝ}, 0 ≤ Mw → ‖t‖ ≤ 1 →
      ‖tateShortX (w * (1 + t)) q -
        (tateShortX w q + tateD 1 w q * t + tateD 2 w q * t ^ 2 + tateD 3 w q * t ^ 3 +
          tateD 4 w q * t ^ 4)‖ ≤ Mw * ‖t‖ ^ 5 →
      ‖tateShortX (w * (1 + t)) q -
        (tateShortX w q + tateD 1 w q * t + tateD 2 w q * t ^ 2)‖ ≤
        (Mw + ‖tateD 3 w q‖ + ‖tateD 4 w q‖) * ‖t‖ ^ 3 := by
    intro w t Mw hMw ht1 h5
    have hid : tateShortX (w * (1 + t)) q -
        (tateShortX w q + tateD 1 w q * t + tateD 2 w q * t ^ 2) =
        (tateShortX (w * (1 + t)) q -
          (tateShortX w q + tateD 1 w q * t + tateD 2 w q * t ^ 2 + tateD 3 w q * t ^ 3 +
            tateD 4 w q * t ^ 4)) +
        t ^ 3 * (tateD 3 w q + tateD 4 w q * t) := by ring
    rw [hid]
    have ht_p : ∀ m : ℕ, ‖t‖ ^ m ≤ 1 := fun m ↦ pow_le_one₀ (norm_nonneg t) ht1
    have h5_3 : Mw * ‖t‖ ^ 5 ≤ Mw * ‖t‖ ^ 3 := by
      calc Mw * ‖t‖ ^ 5 = Mw * ‖t‖ ^ 3 * ‖t‖ ^ 2 := by ring
        _ ≤ Mw * ‖t‖ ^ 3 * 1 :=
            mul_le_mul_of_nonneg_left (ht_p 2) (mul_nonneg hMw (pow_nonneg (norm_nonneg t) 3))
        _ = Mw * ‖t‖ ^ 3 := mul_one _
    have htail : ‖t ^ 3 * (tateD 3 w q + tateD 4 w q * t)‖ ≤
        (‖tateD 3 w q‖ + ‖tateD 4 w q‖) * ‖t‖ ^ 3 := by
      rw [norm_mul, norm_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 3)
      have h_a := norm_add_le (tateD 3 w q) (tateD 4 w q * t)
      have hm4 : ‖tateD 4 w q * t‖ ≤ ‖tateD 4 w q‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht1
      linarith
    calc ‖_ + t ^ 3 * _‖
        ≤ ‖tateShortX (w * (1 + t)) q - _‖ + ‖t ^ 3 * _‖ := norm_add_le _ _
      _ ≤ Mw * ‖t‖ ^ 3 + (‖tateD 3 w q‖ + ‖tateD 4 w q‖) * ‖t‖ ^ 3 :=
          add_le_add (h5.trans h5_3) htail
      _ = (Mw + ‖tateD 3 w q‖ + ‖tateD 4 w q‖) * ‖t‖ ^ 3 := by ring
  have hA_approx : ∀ᶠ k : ℕ in atTop,
      ‖A (q ^ k) - (S₁₂ + (tateC 1 u₁ q - tateC 1 (u₁ * u₂) q) * (q ^ k) +
        (tateC 2 u₁ q - tateC 2 (u₁ * u₂) q) * (q ^ k) ^ 2)‖ ≤ M_tot * ‖q ^ k‖ ^ 3 := by
    filter_upwards [hev] with k hk
    set t := q ^ k
    have ht1 : ‖t‖ ≤ 1 := hk.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))) |>.trans (by norm_num)
    have hδ₁_le : ‖t‖ ≤ δ₁ := hk.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hδ₂_le : ‖t‖ ≤ δ₂ := hk.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hz1 := hdeg2_Z hM₁_pos.le ht1 (hap₁ hδ₁_le).1
    have hz2 := hdeg2_Z hM₂_pos.le ht1 (hap₁₂ hδ₂_le).1
    have hid : A t - (S₁₂ + (tateC 1 u₁ q - tateC 1 (u₁ * u₂) q) * t +
        (tateC 2 u₁ q - tateC 2 (u₁ * u₂) q) * t ^ 2) =
        (tateZeta (u₁ * (1 + t)) q -
          (tateZeta u₁ q + tateC 1 u₁ q * t + tateC 2 u₁ q * t ^ 2)) -
        (tateZeta ((u₁ * u₂) * (1 + t)) q -
          (tateZeta (u₁ * u₂) q + tateC 1 (u₁ * u₂) q * t +
            tateC 2 (u₁ * u₂) q * t ^ 2)) := by
      dsimp only [A, S₁₂]; ring
    rw [hid]
    have hsub := norm_sub_le
      (tateZeta (u₁ * (1 + t)) q - (tateZeta u₁ q + tateC 1 u₁ q * t + tateC 2 u₁ q * t ^ 2))
      (tateZeta ((u₁ * u₂) * (1 + t)) q -
        (tateZeta (u₁ * u₂) q + tateC 1 (u₁ * u₂) q * t + tateC 2 (u₁ * u₂) q * t ^ 2))
    have hKX_nn : 0 ≤ KX * ‖t‖ ^ 3 :=
      mul_nonneg (by dsimp only [KX]; positivity) (pow_nonneg (norm_nonneg t) 3)
    dsimp only [M_tot, KZ]
    linarith
  have hB_approx : ∀ᶠ k : ℕ in atTop,
      ‖B (q ^ k) - ((tateShortX u₁ q + tateShortX u₂ q + tateShortX (u₁ * u₂) q) +
        (tateD 1 u₁ q + tateD 1 (u₁ * u₂) q) * (q ^ k) +
        (tateD 2 u₁ q + tateD 2 (u₁ * u₂) q) * (q ^ k) ^ 2)‖ ≤ M_tot * ‖q ^ k‖ ^ 3 := by
    filter_upwards [hev] with k hk
    set t := q ^ k
    have ht1 : ‖t‖ ≤ 1 := hk.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))) |>.trans (by norm_num)
    have hδ₁_le : ‖t‖ ≤ δ₁ := hk.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hδ₂_le : ‖t‖ ≤ δ₂ := hk.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hx1 := hdeg2_X hM₁_pos.le ht1 (hap₁ hδ₁_le).2
    have hx2 := hdeg2_X hM₂_pos.le ht1 (hap₁₂ hδ₂_le).2
    have hid : B t - ((tateShortX u₁ q + tateShortX u₂ q + tateShortX (u₁ * u₂) q) +
        (tateD 1 u₁ q + tateD 1 (u₁ * u₂) q) * t +
        (tateD 2 u₁ q + tateD 2 (u₁ * u₂) q) * t ^ 2) =
        (tateShortX (u₁ * (1 + t)) q -
          (tateShortX u₁ q + tateD 1 u₁ q * t + tateD 2 u₁ q * t ^ 2)) +
        (tateShortX ((u₁ * u₂) * (1 + t)) q -
          (tateShortX (u₁ * u₂) q + tateD 1 (u₁ * u₂) q * t +
            tateD 2 (u₁ * u₂) q * t ^ 2)) := by
      dsimp only [B]; ring
    rw [hid]
    have hadd := norm_add_le
      (tateShortX (u₁ * (1 + t)) q -
        (tateShortX u₁ q + tateD 1 u₁ q * t + tateD 2 u₁ q * t ^ 2))
      (tateShortX ((u₁ * u₂) * (1 + t)) q -
        (tateShortX (u₁ * u₂) q + tateD 1 (u₁ * u₂) q * t + tateD 2 (u₁ * u₂) q * t ^ 2))
    have hKZ_nn : 0 ≤ KZ * ‖t‖ ^ 3 :=
      mul_nonneg (by dsimp only [KZ]; positivity) (pow_nonneg (norm_nonneg t) 3)
    dsimp only [M_tot, KX]
    linarith
  obtain ⟨_, hc1, hc2⟩ := ultrametric_sq_sub_deg2_coeff_zero hq0 hq1
    S₁₂ (tateC 1 u₁ q - tateC 1 (u₁ * u₂) q) (tateC 2 u₁ q - tateC 2 (u₁ * u₂) q)
    (tateShortX u₁ q + tateShortX u₂ q + tateShortX (u₁ * u₂) q)
    (tateD 1 u₁ q + tateD 1 (u₁ * u₂) q) (tateD 2 u₁ q + tateD 2 (u₁ * u₂) q)
    A B M_tot (by dsimp only [M_tot, KZ, KX]; positivity) hEq hA_approx hB_approx
  have hC1_1 := tateC_one_eq hu₁0 hu₁
  have hC2_1 := tateC_two_eq hu₁0 hu₁
  have hC3_1 := (tateC_three_and_shortY_sq_eq_cubic hq0 hq1 hu₁0 hu₁).1
  have hC1_12 := tateC_one_eq (mul_ne_zero hu₁0 hu₂0) hu₁₂
  have hC2_12 := tateC_two_eq (mul_ne_zero hu₁0 hu₂0) hu₁₂
  have hC3_12 := (tateC_three_and_shortY_sq_eq_cubic hq0 hq1 (mul_ne_zero hu₁0 hu₂0) hu₁₂).1
  have hD1_1 : tateD 1 u₁ q = 2 * tateC 2 u₁ q + tateC 1 u₁ q := by
    dsimp [tateD]; ring
  have hD2_1 : tateD 2 u₁ q = 3 * tateC 3 u₁ q + 2 * tateC 2 u₁ q := by
    dsimp [tateD]
  have hD1_12 : tateD 1 (u₁ * u₂) q = 2 * tateC 2 (u₁ * u₂) q + tateC 1 (u₁ * u₂) q := by
    dsimp [tateD]; ring
  have hD2_12 : tateD 2 (u₁ * u₂) q = 3 * tateC 3 (u₁ * u₂) q + 2 * tateC 2 (u₁ * u₂) q := by
    dsimp [tateD]
  have hA_eq : tateShortA q = -5 * tateS 3 q - 1 / 48 := tateShortA_eq
  rw [hD1_1, hD1_12, hC1_1, hC2_1, hC1_12, hC2_12] at hc1
  rw [hD2_1, hD2_12, hC1_1, hC2_1, hC3_1, hC1_12, hC2_12, hC3_12] at hc2
  constructor
  · linear_combination (1 / 2 : K) * hc1
  · rw [hA_eq]
    linear_combination hc2

/-- **Chord Slope Formula for Tate Short Coordinates (`tateZeta_chord_slope`)**:
`(Z(u₁) + Z(u₂) - Z(u₁ u₂)) * (x_s(u₁) - x_s(u₂)) = y_s(u₁) - y_s(u₂)`. -/
theorem tateZeta_chord_slope {u₁ u₂ q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu₁0 : u₁ ≠ 0) (hu₂0 : u₂ ≠ 0)
    (hu₁ : ∀ m : ℤ, q ^ m * u₁ ≠ 1) (hu₂ : ∀ m : ℤ, q ^ m * u₂ ≠ 1)
    (hu₁₂ : ∀ m : ℤ, q ^ m * (u₁ * u₂) ≠ 1) :
    (tateZeta u₁ q + tateZeta u₂ q - tateZeta (u₁ * u₂) q) *
        (tateShortX u₁ q - tateShortX u₂ q) =
      tateShortY u₁ q - tateShortY u₂ q := by
  have h12 := (tateZeta_shift_coeffs hq0 hq1 hu₁0 hu₂0 hu₁ hu₂ hu₁₂).1
  have hu₂₁ : ∀ m : ℤ, q ^ m * (u₂ * u₁) ≠ 1 := by simpa only [mul_comm] using hu₁₂
  have h21 := (tateZeta_shift_coeffs hq0 hq1 hu₂0 hu₁0 hu₂ hu₁ hu₂₁).1
  rw [mul_comm u₂ u₁] at h21
  linear_combination h12 - h21

/-- **Discriminant Non-Simultaneous-Zero Lemma**:
Because `shortWeierstrassCurve (tateShortA q) (tateShortB q)` is elliptic (`Δ ≠ 0`), no `x : K`
can satisfy both `x³ + A x + B = 0` and `3 x² + A = 0`. -/
theorem tateShort_not_double_root {x q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hcub : x ^ 3 + tateShortA q * x + tateShortB q = 0)
    (hder : 3 * x ^ 2 + tateShortA q = 0) : False := by
  have hΔ_ne : (shortWeierstrassCurve (tateShortA q) (tateShortB q)).Δ ≠ 0 :=
    (shortTateCurve_isElliptic hq0 hq1).isUnit.ne_zero
  rw [shortWeierstrassCurve_Δ] at hΔ_ne
  apply hΔ_ne
  linear_combination
    -16 * ((4 * tateShortA q ^ 2 - 9 * tateShortB q * x + 6 * tateShortA q * x ^ 2) * hder +
      (27 * tateShortB q - 18 * tateShortA q * x) * hcub)

/-- **Injectivity of `tateShortX` up to `u ↦ q^m u^{\pm 1}` (`tateShortX_eq_of_eq`)**:
If `u₁, u₂ ∈ Kˣ \ q^ℤ` satisfy `tateShortX u₁ q = tateShortX u₂ q`, then either
`u₁ u₂⁻¹ ∈ q^ℤ` or `u₁ u₂ ∈ q^ℤ`. -/
theorem tateShortX_eq_of_eq {u₁ u₂ q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu₁0 : u₁ ≠ 0) (hu₂0 : u₂ ≠ 0)
    (hu₁ : ∀ m : ℤ, q ^ m * u₁ ≠ 1) (hu₂ : ∀ m : ℤ, q ^ m * u₂ ≠ 1)
    (hx : tateShortX u₁ q = tateShortX u₂ q) :
    (∃ m : ℤ, q ^ m * (u₁ * u₂⁻¹) = 1) ∨ (∃ m : ℤ, q ^ m * (u₁ * u₂) = 1) := by
  by_contra hnone
  have hdiff : ∀ m : ℤ, q ^ m * (u₁ * u₂⁻¹) ≠ 1 := fun m hm ↦ hnone (Or.inl ⟨m, hm⟩)
  have hprod : ∀ m : ℤ, q ^ m * (u₁ * u₂) ≠ 1 := fun m hm ↦ hnone (Or.inr ⟨m, hm⟩)
  have hy_eq : tateShortY u₁ q = tateShortY u₂ q := by
    have hch := tateZeta_chord_slope hq0 hq1 hu₁0 hu₂0 hu₁ hu₂ hprod
    rw [hx, sub_self, mul_zero] at hch
    exact sub_eq_zero.mp hch.symm
  have hu₂_inv : ∀ m : ℤ, q ^ m * u₂⁻¹ ≠ 1 := by
    intro m hm
    apply hu₂ (-m)
    rw [zpow_neg]
    have h1 : q ^ m = u₂ := (mul_inv_eq_one₀ hu₂0).mp hm
    rw [h1, inv_mul_cancel₀ hu₂0]
  have hy_neg : tateShortY u₁ q = -tateShortY u₂ q := by
    have hch := tateZeta_chord_slope hq0 hq1 hu₁0 (inv_ne_zero hu₂0) hu₁ hu₂_inv hdiff
    rw [tateShortX_inv, ← hx, sub_self, mul_zero, tateShortY_inv hq1] at hch
    linear_combination -hch
  have hy₁0 : tateShortY u₁ q = 0 := by linear_combination (1 / 2 : K) * (hy_eq + hy_neg)
  have hsq := tateZeta_add_sub_sq hq0 hq1 hu₁0 hu₂0 hu₁ hu₂ hprod
  obtain ⟨hsh1, hsh2⟩ := tateZeta_shift_coeffs hq0 hq1 hu₁0 hu₂0 hu₁ hu₂ hprod
  rw [← hx] at hsq
  rw [hy₁0] at hsh1 hsh2
  have hder : 3 * tateShortX u₁ q ^ 2 + tateShortA q = 0 := by
    set S := tateZeta u₁ q + tateZeta u₂ q - tateZeta (u₁ * u₂) q
    linear_combination (-1 / 2 : K) * hsh2 + ((2 * S - 1) / 2) * hsh1 +
      (tateShortX (u₁ * u₂) q - tateShortX u₁ q) * hsq
  have hcub : tateShortX u₁ q ^ 3 + tateShortA q * tateShortX u₁ q + tateShortB q = 0 := by
    have hc := tateShortY_sq_eq_cubic hq0 hq1 hu₁0 hu₁
    rw [hy₁0, zero_pow (by norm_num)] at hc
    exact hc.symm
  exact tateShort_not_double_root hq0 hq1 hcub hder

/-- **Tangent Slope Formula and Nonvanishing `y_s(u) ≠ 0` when `u² ∉ q^ℤ`**:
`2 * (2 Z(u) - Z(u²)) * y_s(u) = 3 x_s(u)² + A_short(q)` and `y_s(u) ≠ 0`. -/
theorem tateZeta_tangent_slope {u q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu0 : u ≠ 0) (hu : ∀ m : ℤ, q ^ m * u ≠ 1) (hu2 : ∀ m : ℤ, q ^ m * (u * u) ≠ 1) :
    2 * (2 * tateZeta u q - tateZeta (u * u) q) * tateShortY u q =
        3 * tateShortX u q ^ 2 + tateShortA q ∧
      tateShortY u q ≠ 0 := by
  have hsq := tateZeta_add_sub_sq hq0 hq1 hu0 hu0 hu hu hu2
  obtain ⟨hsh1, hsh2⟩ := tateZeta_shift_coeffs hq0 hq1 hu0 hu0 hu hu hu2
  have htan : 2 * (2 * tateZeta u q - tateZeta (u * u) q) * tateShortY u q =
      3 * tateShortX u q ^ 2 + tateShortA q := by
    set S := tateZeta u q + tateZeta u q - tateZeta (u * u) q
    have hS : 2 * tateZeta u q - tateZeta (u * u) q = S := by dsimp only [S]; ring
    rw [hS]
    linear_combination (1 / 2 : K) * hsh2 + ((1 - 2 * S) / 2) * hsh1 +
      (tateShortX u q - tateShortX (u * u) q) * hsq
  refine ⟨htan, fun hy0 ↦ ?_⟩
  rw [hy0, mul_zero] at htan
  have hcub : tateShortX u q ^ 3 + tateShortA q * tateShortX u q + tateShortB q = 0 := by
    have hc := tateShortY_sq_eq_cubic hq0 hq1 hu0 hu
    rw [hy0, zero_pow (by norm_num)] at hc
    exact hc.symm
  exact tateShort_not_double_root hq0 hq1 hcub htan.symm

/-- **Analytic Tate Point Map `Kˣ → E_short(q)(K)`**:
Sends `u ∈ q^ℤ` to `0` and `u ∈ Kˣ \ q^ℤ` to `(tateShortX u q, tateShortY u q)`. -/
def tateShortPoint [DecidableEq K] {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (u : Kˣ) :
    (shortWeierstrassCurve (tateShortA q) (tateShortB q)).toAffine.Point := by
  classical
  exact if h : ∃ m : ℤ, q ^ m * (u : K) = 1 then 0
    else Affine.Point.some (tateShortX (u : K) q) (tateShortY (u : K) q)
      (tateShortCurve_nonsingular hq0 hq1 u.ne_zero (fun m hm ↦ h ⟨m, hm⟩))

theorem tateShortPoint_of_pow [DecidableEq K] {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {u : Kˣ} (h : ∃ m : ℤ, q ^ m * (u : K) = 1) :
    tateShortPoint hq0 hq1 u = 0 := by
  unfold tateShortPoint
  split_ifs
  rfl

theorem tateShortPoint_of_not_pow [DecidableEq K] {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {u : Kˣ} (h : ∀ m : ℤ, q ^ m * (u : K) ≠ 1) :
    tateShortPoint hq0 hq1 u =
      Affine.Point.some (tateShortX (u : K) q) (tateShortY (u : K) q)
        (tateShortCurve_nonsingular hq0 hq1 u.ne_zero h) := by
  unfold tateShortPoint
  split_ifs with hex
  · obtain ⟨m, hm⟩ := hex
    exact (h m hm).elim
  · rfl

theorem tateShortPoint_eq_zero_iff [DecidableEq K] {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (u : Kˣ) :
    tateShortPoint hq0 hq1 u = 0 ↔ ∃ m : ℤ, q ^ m * (u : K) = 1 := by
  unfold tateShortPoint
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · constructor
    · intro h0; nomatch h0
    · intro hm; exact (h hm).elim

theorem tateShortPoint_zpow_mul [DecidableEq K] {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (m : ℤ) (u : Kˣ) :
    tateShortPoint hq0 hq1 ((Units.mk0 q (norm_pos_iff.mp hq0)) ^ m * u) =
      tateShortPoint hq0 hq1 u := by
  have hq_ne0 : q ≠ 0 := norm_pos_iff.mp hq0
  have hiff : (∃ k : ℤ, q ^ k * (((Units.mk0 q hq_ne0) ^ m * u : Kˣ) : K) = 1) ↔
      (∃ k : ℤ, q ^ k * (u : K) = 1) := by
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k + m, ?_⟩
      rwa [zpow_add₀ hq_ne0, mul_assoc]
    · rintro ⟨k, hk⟩
      refine ⟨k - m, ?_⟩
      rwa [sub_eq_add_neg, zpow_add₀ hq_ne0, mul_assoc, ← mul_assoc (q ^ (-m)),
        zpow_neg, inv_mul_cancel₀ (zpow_ne_zero m hq_ne0), one_mul]
  by_cases hu : ∃ k : ℤ, q ^ k * (u : K) = 1
  · rw [tateShortPoint_of_pow hq0 hq1 (hiff.mpr hu), tateShortPoint_of_pow hq0 hq1 hu]
  · have hu' : ∀ k : ℤ, q ^ k * (u : K) ≠ 1 := fun k hk ↦ hu ⟨k, hk⟩
    have hmu' : ∀ k : ℤ, q ^ k * (((Units.mk0 q hq_ne0) ^ m * u : Kˣ) : K) ≠ 1 :=
      fun k hk ↦ hu (hiff.mp ⟨k, hk⟩)
    rw [tateShortPoint_of_not_pow hq0 hq1 hmu', tateShortPoint_of_not_pow hq0 hq1 hu']
    simp only [Affine.Point.some.injEq, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    exact ⟨tateShortX_zpow_mul hq_ne0 hq1 m, tateShortY_zpow_mul hq_ne0 hq1 m⟩

theorem tateShortPoint_inv [DecidableEq K] {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (u : Kˣ) :
    tateShortPoint hq0 hq1 u⁻¹ = -tateShortPoint hq0 hq1 u := by
  have hiff : (∃ m : ℤ, q ^ m * ((u⁻¹ : Kˣ) : K) = 1) ↔ (∃ m : ℤ, q ^ m * (u : K) = 1) := by
    simp only [Units.val_inv_eq_inv_val]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      rw [zpow_neg]
      have h1 : q ^ m = (u : K) := (mul_inv_eq_one₀ u.ne_zero).mp hm
      rw [h1, inv_mul_cancel₀ u.ne_zero]
    · rintro ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      rw [zpow_neg]
      have h1 : q ^ m = (u : K)⁻¹ := (mul_eq_one_iff_eq_inv₀ u.ne_zero).mp hm
      rw [h1, inv_inv, mul_inv_cancel₀ u.ne_zero]
  by_cases hu : ∃ m : ℤ, q ^ m * (u : K) = 1
  · rw [tateShortPoint_of_pow hq0 hq1 (hiff.mpr hu), tateShortPoint_of_pow hq0 hq1 hu, neg_zero]
  · have hu' : ∀ m : ℤ, q ^ m * (u : K) ≠ 1 := fun m hm ↦ hu ⟨m, hm⟩
    have hinv' : ∀ m : ℤ, q ^ m * ((u⁻¹ : Kˣ) : K) ≠ 1 := fun m hm ↦ hu (hiff.mp ⟨m, hm⟩)
    rw [tateShortPoint_of_not_pow hq0 hq1 hinv', tateShortPoint_of_not_pow hq0 hq1 hu',
      Affine.Point.neg_some, Affine.Point.some.injEq]
    simp only [Units.val_inv_eq_inv_val]
    refine ⟨tateShortX_inv (u : K) q, ?_⟩
    rw [tateShortY_inv hq1]
    simp [Affine.negY, shortWeierstrassCurve]

/-- **Main Analytic-to-Algebraic Group Homomorphism Theorem (`tateShortPoint_mul`)**:
For every non-archimedean complete field `K` (`[CharZero K]`) and `0 < ‖q‖ < 1`,
`tateShortPoint hq0 hq1 : Kˣ → Multiplicative (E_short(q)(K))` is a group homomorphism with kernel
`q^ℤ`: `tateShortPoint (u₁ * u₂) = tateShortPoint u₁ + tateShortPoint u₂`. -/
theorem tateShortPoint_mul [DecidableEq K] {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (u₁ u₂ : Kˣ) :
    tateShortPoint hq0 hq1 (u₁ * u₂) =
      tateShortPoint hq0 hq1 u₁ + tateShortPoint hq0 hq1 u₂ := by
  have hq_ne0 : q ≠ 0 := norm_pos_iff.mp hq0
  let qU : Kˣ := Units.mk0 q hq_ne0
  by_cases h1 : ∃ m : ℤ, q ^ m * (u₁ : K) = 1
  · obtain ⟨m, hm⟩ := h1
    have hu₁_eq : u₁ = qU ^ (-m) := Units.ext (by
      simp only [qU, zpow_neg, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      exact (mul_eq_one_iff_eq_inv₀ (zpow_ne_zero m hq_ne0)).mp (by rwa [mul_comm]))
    rw [tateShortPoint_of_pow hq0 hq1 ⟨m, hm⟩, zero_add, hu₁_eq, tateShortPoint_zpow_mul]
  · by_cases h2 : ∃ m : ℤ, q ^ m * (u₂ : K) = 1
    · obtain ⟨m, hm⟩ := h2
      have hu₂_eq : u₂ = qU ^ (-m) := Units.ext (by
        simp only [qU, zpow_neg, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Units.val_mk0]
        exact (mul_eq_one_iff_eq_inv₀ (zpow_ne_zero m hq_ne0)).mp (by rwa [mul_comm]))
      rw [tateShortPoint_of_pow hq0 hq1 ⟨m, hm⟩, add_zero, mul_comm u₁ u₂,
        hu₂_eq, tateShortPoint_zpow_mul]
    · by_cases h12 : ∃ m : ℤ, q ^ m * ((u₁ * u₂ : Kˣ) : K) = 1
      · rw [tateShortPoint_of_pow hq0 hq1 h12]
        obtain ⟨m, hm⟩ := h12
        have hu₂_eq : u₂ = qU ^ (-m) * u₁⁻¹ := Units.ext (by
          simp only [qU, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
            Units.val_mk0, zpow_neg]
          rw [Units.val_mul] at hm
          have hqm_ne : q ^ m ≠ 0 := zpow_ne_zero m hq_ne0
          apply mul_left_cancel₀ (mul_ne_zero hqm_ne u₁.ne_zero)
          calc q ^ m * (u₁ : K) * (u₂ : K)
              = 1 := by linear_combination hm
            _ = (q ^ m * (q ^ m)⁻¹) * ((u₁ : K) * (u₁ : K)⁻¹) := by
                rw [mul_inv_cancel₀ hqm_ne, mul_inv_cancel₀ u₁.ne_zero, one_mul]
            _ = q ^ m * (u₁ : K) * ((q ^ m)⁻¹ * (u₁ : K)⁻¹) := by ring)
        rw [hu₂_eq, tateShortPoint_zpow_mul, tateShortPoint_inv, add_neg_cancel]
      · have hu₁ : ∀ m : ℤ, q ^ m * (u₁ : K) ≠ 1 := fun m hm ↦ h1 ⟨m, hm⟩
        have hu₂ : ∀ m : ℤ, q ^ m * (u₂ : K) ≠ 1 := fun m hm ↦ h2 ⟨m, hm⟩
        have h12' : ∀ m : ℤ, q ^ m * ((u₁ * u₂ : Kˣ) : K) ≠ 1 := fun m hm ↦ h12 ⟨m, hm⟩
        have hu₁₂ : ∀ m : ℤ, q ^ m * ((u₁ : K) * (u₂ : K)) ≠ 1 :=
          fun m hm ↦ h12 ⟨m, by simpa only [Units.val_mul] using hm⟩
        have hP₁ := tateShortPoint_of_not_pow hq0 hq1 hu₁
        have hP₂ := tateShortPoint_of_not_pow hq0 hq1 hu₂
        have hP₁₂ := tateShortPoint_of_not_pow hq0 hq1 h12'
        by_cases hx : tateShortX (u₁ : K) q = tateShortX (u₂ : K) q
        · rcases tateShortX_eq_of_eq hq0 hq1 u₁.ne_zero u₂.ne_zero hu₁ hu₂ hx with
            ⟨m, hm⟩ | ⟨m, hm⟩
          · have hu₂_eq : u₂ = qU ^ m * u₁ := Units.ext (by
              simp only [qU, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]
              rw [← mul_assoc] at hm
              exact ((mul_inv_eq_one₀ u₂.ne_zero).mp hm).symm)
            have hcomm : u₁ * (qU ^ m * u₁) = qU ^ m * (u₁ * u₁) := Units.ext (by
              simp only [qU, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]
              ring)
            rw [hu₂_eq, hcomm, tateShortPoint_zpow_mul, tateShortPoint_zpow_mul]
            have hu11' : ∀ k : ℤ, q ^ k * ((u₁ * u₁ : Kˣ) : K) ≠ 1 := by
              intro k hk
              apply hu₁₂ (k - m)
              rw [hu₂_eq]
              simp only [qU, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0] at hk ⊢
              rw [sub_eq_add_neg, zpow_add₀ hq_ne0]
              calc (q ^ k * q ^ (-m)) * ((u₁ : K) * (q ^ m * (u₁ : K)))
                  = q ^ k * (q ^ (-m) * q ^ m) * ((u₁ : K) * (u₁ : K)) := by ring
                _ = q ^ k * ((u₁ : K) * (u₁ : K)) := by
                    rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero m hq_ne0), mul_one]
                _ = 1 := hk
            have hu11 : ∀ k : ℤ, q ^ k * ((u₁ : K) * (u₁ : K)) ≠ 1 := hu11'
            have hP₁₁ := tateShortPoint_of_not_pow hq0 hq1 hu11'
            obtain ⟨htan, hy_ne0⟩ := tateZeta_tangent_slope hq0 hq1 u₁.ne_zero hu₁ hu11
            have hy_ne_neg : tateShortY (u₁ : K) q ≠
                (shortWeierstrassCurve (tateShortA q) (tateShortB q)).toAffine.negY
                  (tateShortX (u₁ : K) q) (tateShortY (u₁ : K) q) := by
              simp only [Affine.negY, shortWeierstrassCurve, zero_mul, sub_zero]
              intro heq
              apply hy_ne0
              linear_combination (1 / 2 : K) * heq
            rw [hP₁₁, hP₁, Affine.Point.add_self_of_Y_ne hy_ne_neg, Affine.Point.some.injEq]
            simp only [Units.val_mul]
            have h2y_ne0 : 2 * tateShortY (u₁ : K) q ≠ 0 := mul_ne_zero (by norm_num) hy_ne0
            have hsl : (shortWeierstrassCurve (tateShortA q) (tateShortB q)).toAffine.slope
                (tateShortX (u₁ : K) q) (tateShortX (u₁ : K) q)
                (tateShortY (u₁ : K) q) (tateShortY (u₁ : K) q) =
                2 * tateZeta (u₁ : K) q - tateZeta ((u₁ : K) * (u₁ : K)) q := by
              rw [Affine.slope_of_Y_ne rfl hy_ne_neg]
              dsimp [Affine.negY, shortWeierstrassCurve]
              have hden : tateShortY (u₁ : K) q -
                  (-tateShortY (u₁ : K) q - 0 * tateShortX (u₁ : K) q - 0) ≠ 0 := by
                intro h0; apply h2y_ne0; linear_combination h0
              rw [div_eq_iff hden]
              linear_combination -htan
            have hsq := tateZeta_add_sub_sq hq0 hq1 u₁.ne_zero u₁.ne_zero hu₁ hu₁ hu11
            have hsh1 := (tateZeta_shift_coeffs hq0 hq1 u₁.ne_zero u₁.ne_zero hu₁ hu₁ hu11).1
            rw [hsl]
            dsimp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, shortWeierstrassCurve]
            refine ⟨?_, ?_⟩
            · linear_combination -hsq
            · linear_combination -hsh1 +
                (2 * tateZeta (u₁ : K) q - tateZeta ((u₁ : K) * (u₁ : K)) q) * hsq
          · exact (hu₁₂ m hm).elim
        · rw [hP₁₂, hP₁, hP₂, Affine.Point.add_of_X_ne hx, Affine.Point.some.injEq]
          simp only [Units.val_mul]
          have hsub_ne : tateShortX (u₁ : K) q - tateShortX (u₂ : K) q ≠ 0 := sub_ne_zero.mpr hx
          have hch := tateZeta_chord_slope hq0 hq1 u₁.ne_zero u₂.ne_zero hu₁ hu₂ hu₁₂
          have hsl : (shortWeierstrassCurve (tateShortA q) (tateShortB q)).toAffine.slope
              (tateShortX (u₁ : K) q) (tateShortX (u₂ : K) q)
              (tateShortY (u₁ : K) q) (tateShortY (u₂ : K) q) =
              tateZeta (u₁ : K) q + tateZeta (u₂ : K) q -
                tateZeta ((u₁ : K) * (u₂ : K)) q := by
            rw [Affine.slope_of_X_ne hx, div_eq_iff hsub_ne]
            exact hch.symm
          have hsq := tateZeta_add_sub_sq hq0 hq1 u₁.ne_zero u₂.ne_zero hu₁ hu₂ hu₁₂
          have hsh1 := (tateZeta_shift_coeffs hq0 hq1 u₁.ne_zero u₂.ne_zero hu₁ hu₂ hu₁₂).1
          rw [hsl]
          dsimp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, shortWeierstrassCurve]
          refine ⟨?_, ?_⟩
          · linear_combination -hsq
          · linear_combination -hsh1 +
              (tateZeta (u₁ : K) q + tateZeta (u₂ : K) q -
                tateZeta ((u₁ : K) * (u₂ : K)) q) * hsq

end TateTaylorAndGroupLaw

end TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

end
