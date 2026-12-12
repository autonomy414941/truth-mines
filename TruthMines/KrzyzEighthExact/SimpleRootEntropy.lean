import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TruthMines.KrzyzEighthExact.LaguerreTransfer

/-!
# Full-Degree Entropy Identity and Simple-Root Lei–Zhang Inequality

This module formalizes Section 3 (Lemma 3.1, Corollary 3.2) and Appendix B (Lemma B.1) of
Xie (`arXiv:2611.00397v1`), establishing the sharp `2 / e` bound in the full-degree simple-root
case (`N = n`, instantiated at `n = 8`):

* `bFun`, `bCoeff`, `bCoeff_self_inversive`: for `B(z) = ∏_{j=0}^{n-1} (1 - α_j z) = ∑_{j=0}^n b_j z^j`
  with pairwise distinct `α_j ∈ 𝕋` and `b_n = ∏_j (-α_j) = 1`, self-inversivity
  `b_{n - j} = conj(b_j)` for `0 ≤ j ≤ n`.
* `qFun`, `qStarFun`, `qFun_ne_zero_closedBall`, `rFun_holomorphic_gt_one`: the decomposition
  `q = B - z B' / n`, `q* = z B' / n`, `B = q + q*`, zero-freeness of `q` on the closed unit disk
  `Metric.closedBall 0 1`, and inner-function properties of `r = q* / q` on a disk of radius `R > 1`.
* `jensen_part_ge`, `remainder_part_ge`, and `simple_root_entropy_le_two_div_e`: elementary
  `log(c / u) ≤ c / u - 1` proof of `J ≥ A log(A / 2)`, weighted `H^2` truncation contraction
  `S(r g) ≤ S(g)` giving `|M_k| ≤ Γ`, finite radial regularization `ρ → 1⁻` avoiding `L^1`
  logarithmic singularity theory, and the final deduction `e^{-t} A ≤ 2 / e`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.KrzyzEighthExact

/-! ## Elementary polynomial coefficient and circle Fourier orthogonality helpers -/

lemma circle_integral_exp_int (m : ℤ) :
    (1 / (2 * Real.pi : ℂ)) *
      (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) =
      if m = 0 then 1 else 0 := by
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    push_cast
    exact one_div_mul_cancel h2pi_ne
  · simp only [hm, ↓reduceIte]
    have hm_c : (m : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    have hderiv :
        ∀ θ : ℝ,
          HasDerivAt (fun t : ℝ => Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) / ((m : ℂ) * Complex.I))
            (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ
      have h1 : HasDerivAt (fun t : ℝ => (m : ℂ) * (t : ℂ) * Complex.I) ((m : ℂ) * Complex.I) θ := by
        have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
        have hm1 := (hc.const_mul (m : ℂ)).mul_const Complex.I
        refine hm1.congr_deriv ?_
        ring
      have h2 := h1.cexp.div_const ((m : ℂ) * Complex.I)
      refine h2.congr_deriv ?_
      exact mul_div_cancel_right₀ _ hm_c
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))
        MeasureTheory.volume 0 (2 * Real.pi) := by
      have hc : Continuous (fun θ : ℝ => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) := by fun_prop
      exact hc.intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ) hint]
    have hper : Complex.exp ((m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      have harg : (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
          (m : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hper]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, sub_self, mul_zero]

lemma taylorCoeff_monomial (j k : ℕ) :
    taylorCoeff (fun z : ℂ => z ^ j) k = if j = k then 1 else 0 := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => z ^ j) (Metric.ball 0 2) :=
    differentiableOn_id.pow j
  rw [taylorCoeff_eq_circle_integral_of_ball hd zero_lt_one one_lt_two k]
  have hrew :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (circlePt 1 θ) ^ j * ((((1 : ℝ) : ℂ) ^ k)⁻¹ * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    unfold circlePt
    simp only [Complex.ofReal_one, one_mul, one_pow, inv_one, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hrew, circle_integral_exp_int ((j : ℤ) - (k : ℤ))]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hne : ((j : ℤ) - (k : ℤ)) ≠ 0 := by omega
    simp [hjk, hne]

lemma taylorCoeff_poly_sum (c : ℕ → ℂ) (d k : ℕ) :
    taylorCoeff (fun z : ℂ => ∑ j ∈ Finset.range (d + 1), c j * z ^ j) k =
      if k ≤ d then c k else 0 := by
  have hterm : ∀ j ∈ Finset.range (d + 1),
      DifferentiableOn ℂ (fun z : ℂ => c j * z ^ j) (Metric.ball 0 2) := by
    intro j _
    have he : (fun z : ℂ => c j * z ^ j) = (fun _ => c j) * (id ^ j) := rfl
    rw [he]; exact (differentiableOn_const _).mul (differentiableOn_id.pow j)
  rw [taylorCoeff_finset_sum_of_ball _ zero_lt_two hterm k]
  have h1 :
      (∑ j ∈ Finset.range (d + 1), taylorCoeff (fun z : ℂ => c j * z ^ j) k) =
        ∑ j ∈ Finset.range (d + 1), (if j = k then c j else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [taylorCoeff_const_mul_of_ball _ zero_lt_two (show DifferentiableOn ℂ (fun z : ℂ => z ^ j) _ from differentiableOn_id.pow j) k,
      taylorCoeff_monomial]
    split_ifs <;> ring
  rw [h1, Finset.sum_ite_eq' (Finset.range (d + 1)) k c]
  by_cases hk : k ≤ d
  · have hlt : k ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    simp [hk, hlt]
  · have hnlt : k ∉ Finset.range (d + 1) := by rw [Finset.mem_range]; omega
    simp [hk, hnlt]

/-- Parseval identity on the unit circle for a degree-`d` polynomial `∑_{j=0}^d c_j z^j`. -/
lemma poly_circle_l2_eq (c : ℕ → ℂ) (d : ℕ) :
    (1 / (2 * Real.pi)) *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖∑ j ∈ Finset.range (d + 1), c j * (circlePt 1 θ) ^ j‖ ^ 2) =
      ∑ j ∈ Finset.range (d + 1), ‖c j‖ ^ 2 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hre_eq :
      ∀ θ : ℝ,
        (‖∑ j ∈ Finset.range (d + 1), c j * (circlePt 1 θ) ^ j‖ ^ 2 : ℝ) =
          (∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1),
            (c j * starRingEnd ℂ (c k)) *
              Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re := by
    intro θ
    have hnorm :
        ((‖∑ j ∈ Finset.range (d + 1), c j * (circlePt 1 θ) ^ j‖ ^ 2 : ℝ) : ℂ) =
          (∑ j ∈ Finset.range (d + 1), c j * (circlePt 1 θ) ^ j) *
            starRingEnd ℂ (∑ k ∈ Finset.range (d + 1), c k * (circlePt 1 θ) ^ k) := by
      simpa [Complex.normSq_eq_norm_sq] using
        (Complex.mul_conj (∑ j ∈ Finset.range (d + 1), c j * (circlePt 1 θ) ^ j)).symm
    have hexp_conj :
        ∀ k : ℕ, starRingEnd ℂ ((circlePt 1 θ) ^ k) = Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) := by
      intro k
      unfold circlePt
      simp only [Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hprod :
        (∑ j ∈ Finset.range (d + 1), c j * (circlePt 1 θ) ^ j) *
            starRingEnd ℂ (∑ k ∈ Finset.range (d + 1), c k * (circlePt 1 θ) ^ k) =
          ∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1),
            (c j * starRingEnd ℂ (c k)) *
              Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, hexp_conj k]
      unfold circlePt
      simp only [Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul]
      rw [show c j * Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I)) *
            (starRingEnd ℂ (c k) * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)) =
          (c j * starRingEnd ℂ (c k)) *
            (Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I)) *
              Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)) by ring,
        ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hre := congrArg Complex.re (hnorm.trans hprod)
    rw [Complex.ofReal_re] at hre
    exact hre
  simp_rw [hre_eq]
  let G : ℝ → ℂ := fun θ =>
    ∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1),
      (c j * starRingEnd ℂ (c k)) *
        Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
  have hG_cont : Continuous G := by
    refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => ?_
    fun_prop
  have hre_int := intervalIntegral.intervalIntegral_re (hG_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
  simp only [RCLike.re_to_complex] at hre_int
  have hG_re : (∫ θ in (0 : ℝ)..(2 * Real.pi), (∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1), c j * starRingEnd ℂ (c k) * Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re) = (∫ θ in (0 : ℝ)..(2 * Real.pi), (G θ).re) := rfl
  rw [hG_re]
  rw [hre_int, ← Complex.re_ofReal_mul]
  have hcast : ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * Real.pi : ℂ) := by push_cast; rfl
  rw [hcast]
  have hint_G :
      (1 / (2 * Real.pi : ℂ)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), G θ) =
        ∑ j ∈ Finset.range (d + 1), ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [G]
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [intervalIntegral.integral_finsetSum]
      · rw [Finset.mul_sum]
        have hinner :
            (∑ k ∈ Finset.range (d + 1),
                (1 / (2 * Real.pi : ℂ)) *
                  ∫ θ in (0 : ℝ)..(2 * Real.pi),
                    c j * starRingEnd ℂ (c k) *
                      Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
              ∑ k ∈ Finset.range (d + 1),
                if k = j then ((‖c k‖ ^ 2 : ℝ) : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [intervalIntegral.integral_const_mul, ← mul_assoc,
            mul_comm (1 / (2 * Real.pi : ℂ)) _, mul_assoc,
            circle_integral_exp_int ((j : ℤ) - (k : ℤ))]
          by_cases hkj : k = j
          · subst hkj
            simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          · have hne : ((j : ℤ) - (k : ℤ)) ≠ 0 := by omega
            simp [hkj, hne]
        rw [hinner, Finset.sum_ite_eq' (Finset.range (d + 1)) j (fun k => ((‖c k‖ ^ 2 : ℝ) : ℂ))]
        simp [hj]
      · intro k _
        have hc : Continuous (fun θ : ℝ =>
          c j * starRingEnd ℂ (c k) *
            Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by fun_prop
        exact hc.intervalIntegrable _ _
    · intro j _
      refine (continuous_finsetSum _ fun k _ => ?_).intervalIntegrable _ _
      fun_prop
  rw [hint_G, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Complex.ofReal_re _

/-! ## Unit-root product `B(z) = ∏_j (1 - α_j z)`, self-inversivity, and `q = B - z B' / n` -/

/-- The degree-`n` unit-root product `B(z) = ∏_{j : Fin n} (1 - α_j z)`. -/
def bFun {n : ℕ} (α : Fin n → ℂ) (z : ℂ) : ℂ :=
  ∏ j : Fin n, (1 - α j * z)

/-- The `k`-th Taylor coefficient `b_k` of `bFun α`. -/
noncomputable def bCoeff {n : ℕ} (α : Fin n → ℂ) (k : ℕ) : ℂ :=
  taylorCoeff (bFun α) k

lemma differentiable_bFun {n : ℕ} (α : Fin n → ℂ) : Differentiable ℂ (bFun α) := by
  intro z
  have h1 : ∀ j : Fin n, DifferentiableAt ℂ (fun w : ℂ => 1 - α j * w) z := fun j =>
    (differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const (α j)).mul differentiableAt_id)
  have he : bFun α = ∏ j : Fin n, fun w : ℂ => 1 - α j * w := by
    funext w; simp [bFun]
  rw [he]
  exact DifferentiableAt.finsetProd (u := Finset.univ) (fun j _ => h1 j)

lemma bFun_exists_coeffs :
    ∀ {n : ℕ} (α : Fin n → ℂ),
      ∃ c : ℕ → ℂ,
        c 0 = 1 ∧ c n = (∏ j : Fin n, (-α j)) ∧
          (∀ z : ℂ, bFun α z = ∑ k ∈ Finset.range (n + 1), c k * z ^ k) := by
  intro n
  induction n with
  | zero =>
    intro α
    refine ⟨fun _ => 1, rfl, by simp, fun z => ?_⟩
    simp [bFun]
  | succ n ih =>
    intro α
    obtain ⟨c₀, hc0, hcn, hpoly⟩ := ih (fun j : Fin n => α j.castSucc)
    let a_last : ℂ := α (Fin.last n)
    let c : ℕ → ℂ := fun k =>
      (if k ≤ n then c₀ k else 0) - a_last * (if 1 ≤ k ∧ k ≤ n + 1 then c₀ (k - 1) else 0)
    refine ⟨c, ?_, ?_, ?_⟩
    · simp [c, hc0]
    · have h1 : ¬ (n + 1 ≤ n) := by omega
      have h2 : 1 ≤ n + 1 ∧ n + 1 ≤ n + 1 := by omega
      simp only [c, h1, ↓reduceIte, h2, and_self, Nat.add_sub_cancel, zero_sub]
      rw [hcn, Fin.prod_univ_castSucc]
      ring
    · intro z
      unfold bFun
      rw [Fin.prod_univ_castSucc]
      change (bFun (fun j : Fin n => α j.castSucc) z) * (1 - a_last * z) = _
      rw [hpoly z]
      have hmul1 :
          (∑ k ∈ Finset.range (n + 1), c₀ k * z ^ k) =
            ∑ k ∈ Finset.range (n + 2), (if k ≤ n then c₀ k else 0) * z ^ k := by
        conv_rhs => rw [Finset.sum_range_succ]
        have hnot : ¬ (n + 1 ≤ n) := by omega
        rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim), zero_mul, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hle : k ≤ n := by have := Finset.mem_range.mp hk; omega
        rw [ite_eq_left_iff.mpr (fun h => (h hle).elim)]
      have hmul2 :
          (∑ k ∈ Finset.range (n + 1), c₀ k * z ^ k) * (a_last * z) =
            ∑ k ∈ Finset.range (n + 2),
              (a_last * (if 1 ≤ k ∧ k ≤ n + 1 then c₀ (k - 1) else 0)) * z ^ k := by
        rw [Finset.sum_range_succ' (fun k =>
          (a_last * (if 1 ≤ k ∧ k ≤ n + 1 then c₀ (k - 1) else 0)) * z ^ k) (n + 1)]
        simp only [show ¬ (1 ≤ 0) by omega, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_lt : k < n + 1 := Finset.mem_range.mp hk
        have hcond : 1 ≤ k + 1 ∧ k + 1 ≤ n + 1 := by omega
        simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
        ring
      calc
        (∑ k ∈ Finset.range (n + 1), c₀ k * z ^ k) * (1 - a_last * z)
            = (∑ k ∈ Finset.range (n + 1), c₀ k * z ^ k) -
                (∑ k ∈ Finset.range (n + 1), c₀ k * z ^ k) * (a_last * z) := by ring
        _ = (∑ k ∈ Finset.range (n + 2), (if k ≤ n then c₀ k else 0) * z ^ k) -
              ∑ k ∈ Finset.range (n + 2),
                (a_last * (if 1 ≤ k ∧ k ≤ n + 1 then c₀ (k - 1) else 0)) * z ^ k := by
              rw [hmul2, hmul1]
        _ = ∑ k ∈ Finset.range (n + 2), c k * z ^ k := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              dsimp [c]; ring

lemma bFun_eq_sum_bCoeff {n : ℕ} (α : Fin n → ℂ) (z : ℂ) :
    bFun α z = ∑ k ∈ Finset.range (n + 1), bCoeff α k * z ^ k := by
  obtain ⟨c, _, _, hpoly⟩ := bFun_exists_coeffs α
  have hfun : bFun α = fun w => ∑ k ∈ Finset.range (n + 1), c k * w ^ k := funext hpoly
  rw [hpoly z]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := by have := Finset.mem_range.mp hk; omega
  unfold bCoeff
  rw [hfun, taylorCoeff_poly_sum c n k, ite_eq_left_iff.mpr (fun h => (h hle).elim)]

lemma bCoeff_zero {n : ℕ} (α : Fin n → ℂ) : bCoeff α 0 = 1 := by
  unfold bCoeff
  rw [taylorCoeff_zero]
  simp [bFun]

lemma bCoeff_top {n : ℕ} (α : Fin n → ℂ) : bCoeff α n = ∏ j : Fin n, (-α j) := by
  obtain ⟨c, _, hcn, hpoly⟩ := bFun_exists_coeffs α
  have hfun : bFun α = fun w => ∑ k ∈ Finset.range (n + 1), c k * w ^ k := funext hpoly
  unfold bCoeff
  rw [hfun, taylorCoeff_poly_sum c n n, ite_eq_left_iff.mpr (fun h => (h le_rfl).elim), hcn]

lemma bCoeff_gt_zero {n : ℕ} (α : Fin n → ℂ) {k : ℕ} (hk : n < k) : bCoeff α k = 0 := by
  obtain ⟨c, _, _, hpoly⟩ := bFun_exists_coeffs α
  have hfun : bFun α = fun w => ∑ k ∈ Finset.range (n + 1), c k * w ^ k := funext hpoly
  unfold bCoeff
  rw [hfun, taylorCoeff_poly_sum c n k]
  have hnot : ¬ k ≤ n := by omega
  simp [hnot]

/-- Self-inversivity of `B(z) = ∏_j (1 - α_j z)` when `|α_j| = 1` and `b_n = 1`:
`b_{n - j} = conj(b_j)` for all `0 ≤ j ≤ n`. -/
lemma bCoeff_self_inversive
    {n : ℕ} (α : Fin n → ℂ) (hα : ∀ j : Fin n, ‖α j‖ = 1) (hbn : bCoeff α n = 1)
    {j : ℕ} (hj : j ≤ n) :
    bCoeff α (n - j) = starRingEnd ℂ (bCoeff α j) := by
  have hprod_conj : (∏ i : Fin n, (-starRingEnd ℂ (α i))) = 1 := by
    have h1 : (∏ i : Fin n, (-starRingEnd ℂ (α i))) = starRingEnd ℂ (∏ i : Fin n, (-α i)) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => by simp
    rw [h1, ← bCoeff_top α, hbn, map_one]
  have hcircle :
      ∀ z : ℂ, ‖z‖ = 1 →
        (∑ k ∈ Finset.range (n + 1), starRingEnd ℂ (bCoeff α (n - k)) * z ^ k) =
          ∑ k ∈ Finset.range (n + 1), bCoeff α k * z ^ k := by
    intro z hz
    have hzz : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      norm_num
    have hlhs :
        (∑ k ∈ Finset.range (n + 1), starRingEnd ℂ (bCoeff α (n - k)) * z ^ k) =
          z ^ n * starRingEnd ℂ (bFun α z) := by
      rw [bFun_eq_sum_bCoeff α z, map_sum, Finset.mul_sum]
      rw [← Finset.sum_range_reflect (fun k => starRingEnd ℂ (bCoeff α (n - k)) * z ^ k) (n + 1)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ n := by have := Finset.mem_range.mp hk; omega
      have hsub : n + 1 - 1 - k = n - k := by omega
      rw [hsub, Nat.sub_sub_self hk_le, map_mul, map_pow]
      have hzpow : z ^ (n - k) = z ^ n * (starRingEnd ℂ z) ^ k := by
        have hnk : n - k + k = n := Nat.sub_add_cancel hk_le
        calc
          z ^ (n - k) = z ^ (n - k) * (z * starRingEnd ℂ z) ^ k := by rw [hzz, one_pow, mul_one]
          _ = (z ^ (n - k) * z ^ k) * (starRingEnd ℂ z) ^ k := by rw [mul_pow]; ring
          _ = z ^ n * (starRingEnd ℂ z) ^ k := by rw [← pow_add, hnk]
      rw [hzpow]
      ring
    rw [hlhs, ← bFun_eq_sum_bCoeff α z]
    unfold bFun
    rw [map_prod]
    have hzn : z ^ n = ∏ _i : Fin n, z := by simp
    rw [hzn, ← Finset.prod_mul_distrib]
    have hfac :
        (∏ i : Fin n, z * starRingEnd ℂ (1 - α i * z)) =
          ∏ i : Fin n, (-starRingEnd ℂ (α i)) * (1 - α i * z) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hai : α i * starRingEnd ℂ (α i) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hα i]
        norm_num
      simp only [map_sub, map_one, map_mul]
      calc
        z * (1 - starRingEnd ℂ (α i) * starRingEnd ℂ z)
            = z - starRingEnd ℂ (α i) * (z * starRingEnd ℂ z) := by ring
        _ = z - starRingEnd ℂ (α i) := by rw [hzz, mul_one]
        _ = z * (α i * starRingEnd ℂ (α i)) - starRingEnd ℂ (α i) := by rw [hai, mul_one]
        _ = (-starRingEnd ℂ (α i)) * (1 - α i * z) := by ring
    rw [hfac, Finset.prod_mul_distrib, hprod_conj, one_mul]
  -- Extract `(n - j)`-th Taylor coefficient via `taylorCoeff_eq_circle_integral_of_ball` at `r = 1 < 2`!
  let P₁ : ℂ → ℂ := fun z => ∑ k ∈ Finset.range (n + 1), starRingEnd ℂ (bCoeff α (n - k)) * z ^ k
  let P₂ : ℂ → ℂ := fun z => ∑ k ∈ Finset.range (n + 1), bCoeff α k * z ^ k
  have hP₁ : DifferentiableOn ℂ P₁ (Metric.ball 0 2) := by
    refine DifferentiableOn.fun_sum fun k _ => ?_
    have he : (fun z => starRingEnd ℂ (bCoeff α (n - k)) * z ^ k) =
        (fun _ => starRingEnd ℂ (bCoeff α (n - k))) * (id ^ k) := rfl
    rw [he]; exact (differentiableOn_const _).mul (differentiableOn_id.pow k)
  have hP₂ : DifferentiableOn ℂ P₂ (Metric.ball 0 2) := by
    refine DifferentiableOn.fun_sum fun k _ => ?_
    have he : (fun z => bCoeff α k * z ^ k) = (fun _ => bCoeff α k) * (id ^ k) := rfl
    rw [he]; exact (differentiableOn_const _).mul (differentiableOn_id.pow k)
  have htc : taylorCoeff P₁ j = taylorCoeff P₂ j := by
    rw [taylorCoeff_eq_circle_integral_of_ball hP₁ zero_lt_one one_lt_two j,
      taylorCoeff_eq_circle_integral_of_ball hP₂ zero_lt_one one_lt_two j]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp only [P₁, P₂]
    rw [hcircle (circlePt 1 θ) (norm_circlePt zero_le_one θ)]
  dsimp [P₁, P₂] at htc
  rw [taylorCoeff_poly_sum _ n j, taylorCoeff_poly_sum _ n j] at htc
  simp only [hj, ↓reduceIte] at htc
  have hconj := congrArg (starRingEnd ℂ) htc
  simpa using hconj

/-! ## `q = B - z B' / n`, `q* = z B' / n`, zero-freeness on `closedBall 0 1`, and `r = q* / q` -/

noncomputable def qCoeff {n : ℕ} (α : Fin n → ℂ) (k : ℕ) : ℂ :=
  ((((n - k : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ) * bCoeff α k

noncomputable def qStarCoeff {n : ℕ} (α : Fin n → ℂ) (k : ℕ) : ℂ :=
  ((((k : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ) * bCoeff α k

noncomputable def qFun {n : ℕ} (α : Fin n → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range n, qCoeff α k * z ^ k

noncomputable def qStarFun {n : ℕ} (α : Fin n → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), qStarCoeff α k * z ^ k

lemma continuous_qFun {n : ℕ} (α : Fin n → ℂ) : Continuous (qFun α) := by
  unfold qFun
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_pow k)

lemma differentiable_qFun {n : ℕ} (α : Fin n → ℂ) : Differentiable ℂ (qFun α) := by
  intro z
  have he : qFun α = ∑ k ∈ Finset.range n, fun w : ℂ => qCoeff α k * w ^ k := by
    funext w; simp [qFun]
  rw [he]
  exact DifferentiableAt.sum fun k _ =>
    (differentiableAt_const _).mul (differentiableAt_id.pow k)

lemma differentiable_qStarFun {n : ℕ} (α : Fin n → ℂ) : Differentiable ℂ (qStarFun α) := by
  intro z
  have he : qStarFun α = ∑ k ∈ Finset.range (n + 1), fun w : ℂ => qStarCoeff α k * w ^ k := by
    funext w; simp [qStarFun]
  rw [he]
  exact DifferentiableAt.sum fun k _ =>
    (differentiableAt_const _).mul (differentiableAt_id.pow k)

lemma qStarFun_zero {n : ℕ} (α : Fin n → ℂ) : qStarFun α 0 = 0 := by
  unfold qStarFun
  rw [Finset.sum_range_succ']
  simp [qStarCoeff]

lemma bFun_eq_qFun_add_qStarFun {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℂ) (z : ℂ) :
    bFun α z = qFun α z + qStarFun α z := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  rw [bFun_eq_sum_bCoeff α z]
  unfold qFun qStarFun
  have hq_pad :
      (∑ k ∈ Finset.range n, qCoeff α k * z ^ k) =
        ∑ k ∈ Finset.range (n + 1), qCoeff α k * z ^ k := by
    rw [Finset.sum_range_succ]
    simp [qCoeff]
  rw [hq_pad, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := by have := Finset.mem_range.mp hk; omega
  rw [← add_mul]
  congr 1
  unfold qCoeff qStarCoeff
  rw [← add_mul]
  have hsum_nat : ((n - k : ℕ) : ℝ) + (k : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hle
  have h1 : (((n - k : ℕ) : ℝ) / (n : ℝ) + (k : ℝ) / (n : ℝ) : ℝ) = 1 := by
    rw [← add_div, hsum_nat, div_self hn_ne]
  have h1c : ((((n - k : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ) + (((k : ℝ) / (n : ℝ) : ℝ) : ℂ) = 1 := by
    exact_mod_cast h1
  rw [h1c, one_mul]

lemma mul_qStarFun_eq_z_mul_deriv_bFun {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℂ) (z : ℂ) :
    (n : ℂ) * qStarFun α z = z * deriv (bFun α) z := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv :
      HasDerivAt (bFun α)
        (∑ k ∈ Finset.range (n + 1), bCoeff α k * ((k : ℂ) * z ^ (k - 1))) z := by
    have hfun : bFun α = ∑ k ∈ Finset.range (n + 1), fun w : ℂ => bCoeff α k * w ^ k := by
      funext w; rw [bFun_eq_sum_bCoeff]; simp
    rw [hfun]
    refine HasDerivAt.sum fun k _ => ?_
    simpa using (hasDerivAt_pow k z).const_mul (bCoeff α k)
  rw [hderiv.deriv, Finset.mul_sum]
  unfold qStarFun
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold qStarCoeff
  rcases k with _ | m
  · simp
  · have hm : m + 1 - 1 = m := rfl
    rw [hm]
    push_cast
    field_simp [hn_ne]
    ring

lemma deriv_bFun_prod_formula {n : ℕ} (α : Fin n → ℂ) (z : ℂ) :
    deriv (bFun α) z =
      ∑ j : Fin n, (-α j) * ∏ i ∈ Finset.univ.erase j, (1 - α i * z) := by
  have hterm : ∀ j : Fin n, HasDerivAt (fun w : ℂ => 1 - α j * w) (-α j) z := by
    intro j
    have h0 := (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).const_mul (α j))
    have he : (fun w : ℂ => 1 - α j * w) = (fun _ : ℂ => (1 : ℂ)) - (fun w : ℂ => α j * w) := rfl
    rw [he]
    exact h0.congr_deriv (by ring)
  have hprod := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin n))) (fun j _ => hterm j)
  have he : bFun α = ∏ j ∈ (Finset.univ : Finset (Fin n)), fun w : ℂ => 1 - α j * w := by
    funext w; simp [bFun]
  rw [he, hprod.deriv]
  refine Finset.sum_congr rfl fun j _ => by simp [smul_eq_mul, mul_comm]

lemma qStarFun_eq_circle_reflect
    {n : ℕ} (α : Fin n → ℂ) (hα : ∀ j : Fin n, ‖α j‖ = 1) (hbn : bCoeff α n = 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    z ^ n * starRingEnd ℂ (qFun α z) = qStarFun α z := by
  have hzz : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have hq_pad :
      qFun α z = ∑ k ∈ Finset.range (n + 1), qCoeff α k * z ^ k := by
    unfold qFun
    rw [Finset.sum_range_succ]
    simp [qCoeff]
  rw [hq_pad, map_sum, Finset.mul_sum]
  unfold qStarFun
  rw [← Finset.sum_range_reflect (fun k => qStarCoeff α k * z ^ k) (n + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ n := by have := Finset.mem_range.mp hk; omega
  have hsub : n + 1 - 1 - k = n - k := by omega
  rw [hsub]
  unfold qCoeff qStarCoeff
  rw [map_mul, map_mul, map_pow, Complex.conj_ofReal,
    bCoeff_self_inversive α hα hbn hk_le]
  have hzpow : z ^ (n - k) = z ^ n * (starRingEnd ℂ z) ^ k := by
    have hnk : n - k + k = n := Nat.sub_add_cancel hk_le
    calc
      z ^ (n - k) = z ^ (n - k) * (z * starRingEnd ℂ z) ^ k := by rw [hzz, one_pow, mul_one]
      _ = (z ^ (n - k) * z ^ k) * (starRingEnd ℂ z) ^ k := by rw [mul_pow]; ring
      _ = z ^ n * (starRingEnd ℂ z) ^ k := by rw [← pow_add, hnk]
  rw [hzpow]
  ring

lemma norm_qStarFun_eq_norm_qFun_of_circle
    {n : ℕ} (α : Fin n → ℂ) (hα : ∀ j : Fin n, ‖α j‖ = 1) (hbn : bCoeff α n = 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖qStarFun α z‖ = ‖qFun α z‖ := by
  rw [← qStarFun_eq_circle_reflect α hα hbn hz, norm_mul, norm_pow, hz, one_pow, one_mul,
    RCLike.norm_conj]

private lemma neg_div_one_sub_re_lt_half {u : ℂ} (hu : ‖u‖ < 1) :
    ((-u) / (1 - u)).re < 1 / 2 := by
  have hden_ne : 1 - u ≠ 0 := one_sub_ne_zero_of_mem_ball (by
    rw [Metric.mem_ball, dist_zero_right]; exact hu)
  have hnorm_pos : 0 < ‖1 - u‖ ^ 2 := by
    have : 0 < ‖1 - u‖ := norm_pos_iff.mpr hden_ne
    positivity
  have hident :
      (1 / 2 : ℝ) - ((-u) / (1 - u)).re = (1 - ‖u‖ ^ 2) / (2 * ‖1 - u‖ ^ 2) := by
    have hconj_ne : starRingEnd ℂ (1 - u) ≠ 0 := by rwa [ne_eq, map_eq_zero]
    have hmul : (1 - u) * starRingEnd ℂ (1 - u) = ((‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (1 - u)
    have hdiv : (-u) / (1 - u) = ((-u) * starRingEnd ℂ (1 - u)) / ((‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hmul, mul_div_mul_right _ _ hconj_ne]
    rw [hdiv, Complex.div_ofReal_re]
    have hre1 : ((-u) * starRingEnd ℂ (1 - u)).re = -u.re + ‖u‖ ^ 2 := by
      simp [ ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hre2 : ‖1 - u‖ ^ 2 = 1 - 2 * u.re + ‖u‖ ^ 2 := by
      simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [hre1]
    field_simp [hnorm_pos.ne']
    nlinarith [hre2]
  have hnum_pos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have hrhs_pos : 0 < (1 - ‖u‖ ^ 2) / (2 * ‖1 - u‖ ^ 2) := by positivity
  linarith

/-- **Zero-freeness of `q = B - z B' / n` on the closed unit disk** (Xie Lemma B.1):
for `n ≥ 2` and pairwise distinct unit-circle roots `α_j ∈ 𝕋` with `b_n = 1`,
`qFun α z ≠ 0` for every `z ∈ Metric.closedBall 0 1`. -/
theorem qFun_ne_zero_closedBall
    {n : ℕ} (hn : 2 ≤ n) (α : Fin n → ℂ)
    (hinj : Function.Injective α) (hα : ∀ j : Fin n, ‖α j‖ = 1) (hbn : bCoeff α n = 1) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, qFun α z ≠ 0 := by
  intro z hz_mem hqz
  have hz_le : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_mem
  have hn1 : 1 ≤ n := by omega
  rcases lt_or_eq_of_le hz_le with hz_lt | hz_eq
  · -- Inside the open disk `‖z‖ < 1`: `Re(z B'(z) / B(z)) < n / 2 < n`.
    have hb_ne : bFun α z ≠ 0 := by
      unfold bFun
      rw [Finset.prod_ne_zero_iff]
      intro j _
      apply one_sub_ne_zero_of_mem_ball
      rw [Metric.mem_ball, dist_zero_right, norm_mul, hα j, one_mul]
      exact hz_lt
    have hB_eq : bFun α z = qStarFun α z := by
      rw [bFun_eq_qFun_add_qStarFun hn1 α z, hqz, zero_add]
    have hlogd_eq : (z * deriv (bFun α) z) / bFun α z = (n : ℂ) := by
      rw [← mul_qStarFun_eq_z_mul_deriv_bFun hn1 α z, ← hB_eq]
      exact mul_div_cancel_right₀ (n : ℂ) hb_ne
    have hlogd_sum :
        (z * deriv (bFun α) z) / bFun α z =
          ∑ j : Fin n, (-(α j * z)) / (1 - α j * z) := by
      rw [deriv_bFun_prod_formula, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hfac_ne : 1 - α j * z ≠ 0 := by
        apply one_sub_ne_zero_of_mem_ball
        rw [Metric.mem_ball, dist_zero_right, norm_mul, hα j, one_mul]
        exact hz_lt
      have hprod_split :
          (1 - α j * z) * (∏ i ∈ Finset.univ.erase j, (1 - α i * z)) = bFun α z :=
        Finset.mul_prod_erase Finset.univ (fun i => 1 - α i * z) (Finset.mem_univ j)
      have hp_ne : (∏ i ∈ Finset.univ.erase j, (1 - α i * z)) ≠ 0 :=
        fun h0 => hb_ne (by rw [← hprod_split, h0, mul_zero])
      rw [← hprod_split]
      calc
        z * (-α j * ∏ i ∈ Finset.univ.erase j, (1 - α i * z)) /
            ((1 - α j * z) * ∏ i ∈ Finset.univ.erase j, (1 - α i * z))
            = (-(α j * z) * ∏ i ∈ Finset.univ.erase j, (1 - α i * z)) /
                ((1 - α j * z) * ∏ i ∈ Finset.univ.erase j, (1 - α i * z)) := by ring
        _ = (-(α j * z)) / (1 - α j * z) := mul_div_mul_right _ _ hp_ne
    have hre_lt : ((z * deriv (bFun α) z) / bFun α z).re < (n : ℝ) / 2 := by
      rw [hlogd_sum, Complex.re_sum]
      have hsum_lt :
          (∑ j : Fin n, ((-(α j * z)) / (1 - α j * z)).re) <
            ∑ _j : Fin n, (1 / 2 : ℝ) := by
        have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := by
          exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        refine Finset.sum_lt_sum_of_nonempty hne_univ fun j _ => ?_
        apply neg_div_one_sub_re_lt_half
        rw [norm_mul, hα j, one_mul]
        exact hz_lt
      simpa [div_eq_mul_inv] using hsum_lt
    have hre_eq : ((z * deriv (bFun α) z) / bFun α z).re = (n : ℝ) := by
      rw [hlogd_eq, Complex.natCast_re]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    linarith
  · -- On the unit circle `‖z‖ = 1`: `q(z) = 0 → q*(z) = 0 → B(z) = B'(z) = 0`, contradicting simplicity!
    have hqstar_zero : qStarFun α z = 0 := by
      rw [← norm_eq_zero, norm_qStarFun_eq_norm_qFun_of_circle α hα hbn hz_eq, hqz, norm_zero]
    have hb_zero : bFun α z = 0 := by
      rw [bFun_eq_qFun_add_qStarFun hn1 α z, hqz, hqstar_zero, add_zero]
    have hz_ne : z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hz_eq; norm_num at hz_eq
    have hdb_zero : deriv (bFun α) z = 0 := by
      have h1 := mul_qStarFun_eq_z_mul_deriv_bFun hn1 α z
      rw [hqstar_zero, mul_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hz_ne
    unfold bFun at hb_zero
    rw [Finset.prod_eq_zero_iff] at hb_zero
    obtain ⟨j₀, _, hj₀⟩ := hb_zero
    have hdb_val :
        deriv (bFun α) z = (-α j₀) * ∏ i ∈ Finset.univ.erase j₀, (1 - α i * z) := by
      rw [deriv_bFun_prod_formula]
      refine Finset.sum_eq_single j₀ ?_ (fun h => (h (Finset.mem_univ j₀)).elim)
      intro j _ hj_ne
      have hj₀_mem : j₀ ∈ Finset.univ.erase j :=
        Finset.mem_erase.mpr ⟨hj_ne.symm, Finset.mem_univ j₀⟩
      have hprod_zero : (∏ i ∈ Finset.univ.erase j, (1 - α i * z)) = 0 :=
        Finset.prod_eq_zero hj₀_mem hj₀
      rw [hprod_zero, mul_zero]
    rw [hdb_zero] at hdb_val
    have hαj₀_ne : -α j₀ ≠ 0 := by
      intro h0
      have : α j₀ = 0 := neg_eq_zero.mp h0
      have hn := hα j₀
      rw [this, norm_zero] at hn
      norm_num at hn
    have hprod_erase_zero : (∏ i ∈ Finset.univ.erase j₀, (1 - α i * z)) = 0 :=
      (mul_eq_zero.mp hdb_val.symm).resolve_left hαj₀_ne
    rw [Finset.prod_eq_zero_iff] at hprod_erase_zero
    obtain ⟨i, hi_mem, hi_zero⟩ := hprod_erase_zero
    have hi_ne : i ≠ j₀ := (Finset.mem_erase.mp hi_mem).1
    have h1 : α i * z = 1 := (sub_eq_zero.mp hi_zero).symm
    have h2 : α j₀ * z = 1 := (sub_eq_zero.mp hj₀).symm
    have heq_α : α i = α j₀ := mul_right_cancel₀ hz_ne (h1.trans h2.symm)
    exact hi_ne (hinj heq_α)

/-! ## Neighborhood zero-freeness of `q`, Schwarz bound for `r = q* / q`, and Jensen bound `J` -/

lemma exists_radius_gt_one_qFun_ne_zero
    {n : ℕ} (hn : 2 ≤ n) (α : Fin n → ℂ)
    (hinj : Function.Injective α) (hα : ∀ j : Fin n, ‖α j‖ = 1) (hbn : bCoeff α n = 1) :
    ∃ R : ℝ, 1 < R ∧ ∀ z ∈ Metric.ball (0 : ℂ) R, qFun α z ≠ 0 := by
  have hcb_ne := qFun_ne_zero_closedBall hn α hinj hα hbn
  have hcont_norm : Continuous (fun z : ℂ => ‖qFun α z‖) := (continuous_qFun α).norm
  have hne_cb : (Metric.closedBall (0 : ℂ) 1).Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn hne_cb hcont_norm.continuousOn
  let μ : ℝ := ‖qFun α z₀‖
  have hμ_pos : 0 < μ := norm_pos_iff.mpr (hcb_ne z₀ hz₀_mem)
  have hucont : UniformContinuousOn (fun z : ℂ => ‖qFun α z‖) (Metric.closedBall (0 : ℂ) 2) :=
    (isCompact_closedBall (0 : ℂ) 2).uniformContinuousOn_of_continuous hcont_norm.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hucont
  obtain ⟨δ, hδ_pos, hδ⟩ := hucont (μ / 2) (by positivity)
  let R : ℝ := min 2 (1 + δ / 2)
  have hR_gt : 1 < R := lt_min one_lt_two (by linarith)
  refine ⟨R, hR_gt, ?_⟩
  intro z hz_ball
  have hz_lt : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
  by_cases hz1 : ‖z‖ ≤ 1
  · exact hcb_ne z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz1)
  · have hz_gt1 : 1 < ‖z‖ := lt_of_not_ge hz1
    have hz_pos : 0 < ‖z‖ := lt_trans zero_lt_one hz_gt1
    let w : ℂ := ((‖z‖ : ℂ)⁻¹) * z
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hz_pos.le,
        inv_mul_cancel₀ hz_pos.ne']
    have hw_cb1 : w ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw_norm.le
    have hw_cb2 : w ∈ Metric.closedBall (0 : ℂ) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right, hw_norm]; norm_num
    have hz_cb2 : z ∈ Metric.closedBall (0 : ℂ) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_trans hz_lt.le (min_le_left _ _)
    have hdist_zw : dist z w < δ := by
      rw [dist_eq_norm]
      have hzw : z - w = (((‖z‖ - 1 : ℝ) / ‖z‖ : ℝ) : ℂ) * z := by
        dsimp [w]
        have hzc : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
        push_cast
        field_simp [hzc]
      rw [hzw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hsimp : ((‖z‖ - 1) / ‖z‖) * ‖z‖ = ‖z‖ - 1 := div_mul_cancel₀ _ hz_pos.ne'
      rw [hsimp]
      have hzR : ‖z‖ < 1 + δ / 2 := lt_of_lt_of_le hz_lt (min_le_right _ _)
      linarith
    have hclose := hδ z hz_cb2 w hw_cb2 hdist_zw
    rw [Real.dist_eq] at hclose
    have hw_ge : μ ≤ ‖qFun α w‖ := hz₀_min hw_cb1
    have hz_pos_q : 0 < ‖qFun α z‖ := by
      have := abs_sub_lt_iff.mp hclose
      linarith
    exact norm_pos_iff.mp hz_pos_q

/-- The inner rational function `r(z) = q*(z) / q(z)`. -/
noncomputable def rFun {n : ℕ} (α : Fin n → ℂ) (z : ℂ) : ℂ :=
  qStarFun α z / qFun α z

/-- Quotient `r(z) / z = (∑_{k=0}^{n-1} q*_{k+1} z^k) / q(z)` without the root at `0`. -/
noncomputable def rQuotFun {n : ℕ} (α : Fin n → ℂ) (z : ℂ) : ℂ :=
  (∑ k ∈ Finset.range n, qStarCoeff α (k + 1) * z ^ k) / qFun α z

lemma rFun_eq_mul_rQuotFun {n : ℕ} (α : Fin n → ℂ) (z : ℂ) :
    rFun α z = z * rQuotFun α z := by
  unfold rFun rQuotFun qStarFun
  rw [Finset.sum_range_succ']
  simp only [qStarCoeff, Nat.cast_zero, zero_div, Complex.ofReal_zero, zero_mul, add_zero,
    mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_succ']
  ring

lemma rFun_zero {n : ℕ} (α : Fin n → ℂ) : rFun α 0 = 0 := by
  rw [rFun_eq_mul_rQuotFun, zero_mul]

lemma norm_rFun_circle
    {n : ℕ} (hn : 2 ≤ n) (α : Fin n → ℂ)
    (hinj : Function.Injective α) (hα : ∀ j : Fin n, ‖α j‖ = 1) (hbn : bCoeff α n = 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖rFun α z‖ = 1 := by
  have hq_ne : qFun α z ≠ 0 := qFun_ne_zero_closedBall hn α hinj hα hbn z
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hz.le)
  unfold rFun
  rw [norm_div, norm_qStarFun_eq_norm_qFun_of_circle α hα hbn hz,
    div_self (norm_ne_zero_iff.mpr hq_ne)]

/-- Cauchy power bound: if `g` is holomorphic on `Metric.ball 0 R` (`R > 1`) and `‖g(z)‖ ≤ 1` on
`‖z‖ = 1`, then `‖g(z)‖ ≤ 1` on `Metric.closedBall 0 1`. -/
lemma norm_le_one_closedBall_of_circle_le_one
    {g : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hcircle : ∀ z : ℂ, ‖z‖ = 1 → ‖g z‖ ≤ 1) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖g z‖ ≤ 1 := by
  intro z₀ hz₀
  have hz₀_le : ‖z₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz₀
  rcases eq_or_lt_of_le hz₀_le with hz1 | hz_lt
  · exact hcircle z₀ hz1
  · have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hpow_bound : ∀ m : ℕ, ‖g z₀‖ ^ m ≤ 1 / (1 - ‖z₀‖) := by
      intro m
      have hgm_cb : DifferentiableOn ℂ (fun z => (g z) ^ m) (Metric.closedBall 0 1) :=
        (hg.pow m).mono (Metric.closedBall_subset_ball hR)
      have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hz_lt
      have hci := hgm_cb.circleIntegral_sub_inv_smul hz₀_ball
      have hrew :
          (∮ z in C(0, 1), (z - z₀)⁻¹ • (g z) ^ m) =
            Complex.I *
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                (g (circlePt 1 θ)) ^ m * (circlePt 1 θ / (circlePt 1 θ - z₀)) := by
        rw [circleIntegral, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have hcm : circleMap 0 1 θ = circlePt 1 θ := by simp [circleMap, circlePt]
        have hdcm : deriv (circleMap 0 1) θ = circlePt 1 θ * Complex.I := by
          simp [deriv_circleMap, circleMap, circlePt]
        rw [hcm, hdcm]
        simp only [smul_eq_mul, div_eq_mul_inv]
        ring
      rw [hrew] at hci
      simp only [smul_eq_mul] at hci
      have h2pi_c : (2 * Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hval :
          (g z₀) ^ m =
            (1 / (2 * Real.pi : ℂ)) *
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                (g (circlePt 1 θ)) ^ m * (circlePt 1 θ / (circlePt 1 θ - z₀)) := by
        have hI : Complex.I * ((2 * Real.pi : ℂ) * (g z₀) ^ m) =
            Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (g (circlePt 1 θ)) ^ m * (circlePt 1 θ / (circlePt 1 θ - z₀)) := by
          calc
            Complex.I * ((2 * Real.pi : ℂ) * (g z₀) ^ m) =
                (2 * Real.pi * Complex.I) * (g z₀) ^ m := by ring
            _ = _ := hci.symm
        have hm := mul_left_cancel₀ Complex.I_ne_zero hI
        calc
          (g z₀) ^ m = (1 / (2 * Real.pi : ℂ)) * ((2 * Real.pi : ℂ) * (g z₀) ^ m) := by
            field_simp [h2pi_c]
          _ = _ := by rw [hm]
      have hnorm_eq : ‖(g z₀) ^ m‖ = ‖g z₀‖ ^ m := norm_pow _ _
      rw [← hnorm_eq, hval, norm_mul]
      have h1 : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
        rw [one_div, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg h2pi.le, one_div]
      rw [h1]
      have hpt :
          ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
            ‖(g (circlePt 1 θ)) ^ m * (circlePt 1 θ / (circlePt 1 θ - z₀))‖ ≤
              1 / (1 - ‖z₀‖) := by
        intro θ _
        rw [norm_mul, norm_pow, norm_div, norm_circlePt zero_le_one θ]
        have hgc : ‖g (circlePt 1 θ)‖ ≤ 1 := hcircle _ (norm_circlePt zero_le_one θ)
        have hgp : ‖g (circlePt 1 θ)‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hgc
        have hden_ge : 1 - ‖z₀‖ ≤ ‖circlePt 1 θ - z₀‖ := by
          have htri := norm_sub_norm_le (circlePt 1 θ) z₀
          rw [norm_circlePt zero_le_one θ] at htri
          linarith
        have hdiv_le : 1 / ‖circlePt 1 θ - z₀‖ ≤ 1 / (1 - ‖z₀‖) :=
          one_div_le_one_div_of_le (by linarith) hden_ge
        calc
          ‖g (circlePt 1 θ)‖ ^ m * (1 / ‖circlePt 1 θ - z₀‖)
              ≤ 1 * (1 / (1 - ‖z₀‖)) :=
                mul_le_mul hgp hdiv_le (by positivity) zero_le_one
          _ = 1 / (1 - ‖z₀‖) := one_mul _
      have hint_le :
          ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
              (g (circlePt 1 θ)) ^ m * (circlePt 1 θ / (circlePt 1 θ - z₀))‖ ≤
            (1 / (1 - ‖z₀‖)) * (2 * Real.pi) := by
        simpa [Real.norm_of_nonneg h2pi.le] using
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      calc
        1 / (2 * Real.pi) *
            ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
              (g (circlePt 1 θ)) ^ m * (circlePt 1 θ / (circlePt 1 θ - z₀))‖
            ≤ 1 / (2 * Real.pi) * ((1 / (1 - ‖z₀‖)) * (2 * Real.pi)) :=
              mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = 1 / (1 - ‖z₀‖) := by field_simp [h2pi.ne']
    by_contra hgt
    have hgt1 : 1 < ‖g z₀‖ := lt_of_not_ge hgt
    obtain ⟨m, hm⟩ := exists_nat_gt ((1 / (1 - ‖z₀‖)) / (‖g z₀‖ - 1))
    -- Bernoulli inequality `1 + m * (a - 1) ≤ a ^ m` for `a > 1`!
    have hbern : 1 + (m : ℝ) * (‖g z₀‖ - 1) ≤ ‖g z₀‖ ^ m := by
      have hsub_pos : 0 ≤ ‖g z₀‖ - 1 := by linarith
      have h1 := one_add_mul_sub_le_pow (a := ‖g z₀‖) (by linarith) m
      linarith
    have hdiv_lt : 1 / (1 - ‖z₀‖) < (m : ℝ) * (‖g z₀‖ - 1) :=
      (div_lt_iff₀ (by linarith)).mp hm
    have hpm := hpow_bound m
    linarith

/-- Schwarz bound `‖r(z)‖ ≤ ‖z‖` on the closed unit disk `Metric.closedBall 0 1`. -/
lemma norm_rFun_le_norm_closedBall
    {n : ℕ} (hn : 2 ≤ n) (α : Fin n → ℂ)
    (hinj : Function.Injective α) (hα : ∀ j : Fin n, ‖α j‖ = 1) (hbn : bCoeff α n = 1) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖rFun α z‖ ≤ ‖z‖ := by
  obtain ⟨R, hR, hqR⟩ := exists_radius_gt_one_qFun_ne_zero hn α hinj hα hbn
  have hrQ_diff : DifferentiableOn ℂ (rQuotFun α) (Metric.ball 0 R) := by
    unfold rQuotFun
    have hnum : DifferentiableOn ℂ (fun z => ∑ k ∈ Finset.range n, qStarCoeff α (k + 1) * z ^ k)
        (Metric.ball 0 R) := by
      refine DifferentiableOn.fun_sum fun k _ => ?_
      have he : (fun z => qStarCoeff α (k + 1) * z ^ k) =
          (fun _ => qStarCoeff α (k + 1)) * (id ^ k) := rfl
      rw [he]; exact (differentiableOn_const _).mul (differentiableOn_id.pow k)
    exact hnum.div (differentiable_qFun α).differentiableOn hqR
  have hrQ_circle : ∀ z : ℂ, ‖z‖ = 1 → ‖rQuotFun α z‖ ≤ 1 := by
    intro z hz
    have h1 := norm_rFun_circle hn α hinj hα hbn hz
    rw [rFun_eq_mul_rQuotFun, norm_mul, hz, one_mul] at h1
    exact h1.le
  have hrQ_cb := norm_le_one_closedBall_of_circle_le_one hR hrQ_diff hrQ_circle
  intro z hz
  rw [rFun_eq_mul_rQuotFun, norm_mul]
  calc
    ‖z‖ * ‖rQuotFun α z‖ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left (hrQ_cb z hz) (norm_nonneg z)
    _ = ‖z‖ := mul_one _

/-- **Jensen lower bound `J ≥ A log(A / 2)`** (Xie Lemma B.1), proved directly from
`Real.log (c / u) ≤ c / u - 1` without measure-theoretic density projections. -/
theorem jensen_part_ge
    {n : ℕ} (hn : 2 ≤ n) (α : Fin n → ℂ)
    (hinj : Function.Injective α) (hα : ∀ j : Fin n, ‖α j‖ = 1) (hbn : bCoeff α n = 1) :
    let A : ℝ := ∑ k ∈ Finset.range (n + 1), ‖bCoeff α k‖ ^ 2
    A * Real.log (A / 2) ≤
      (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖bFun α (circlePt 1 θ)‖ ^ 2 * Real.log (‖qFun α (circlePt 1 θ)‖ ^ 2) := by
  intro A
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hA_pos : 0 < A := by
    dsimp [A]
    rw [Finset.sum_range_succ']
    have h0 : ‖bCoeff α 0‖ ^ 2 = 1 := by rw [bCoeff_zero]; norm_num
    have hrest : 0 ≤ ∑ k ∈ Finset.range n, ‖bCoeff α (k + 1)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hc_pos : 0 < A / 2 := by positivity
  obtain ⟨R, hR, hqR⟩ := exists_radius_gt_one_qFun_ne_zero hn α hinj hα hbn
  have hr_diff : DifferentiableOn ℂ (rFun α) (Metric.ball 0 R) :=
    (differentiable_qStarFun α).differentiableOn.div (differentiable_qFun α).differentiableOn hqR
  have hr_avg_zero :
      (1 / (2 * Real.pi : ℂ)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), rFun α (circlePt 1 θ)) = 0 := by
    have htc := taylorCoeff_eq_circle_integral_of_ball hr_diff zero_lt_one hR 0
    rw [taylorCoeff_zero, rFun_zero] at htc
    simpa using htc.symm
  have hr_re_zero : (∫ θ in (0 : ℝ)..(2 * Real.pi), (rFun α (circlePt 1 θ)).re) = 0 := by
    have hcont : Continuous (fun θ : ℝ => rFun α (circlePt 1 θ)) :=
      hr_diff.continuousOn.comp_continuous (continuous_circlePt 1)
        (fun θ => by rw [Metric.mem_ball, dist_zero_right, norm_circlePt zero_le_one θ]; exact hR)
    have hre := intervalIntegral.intervalIntegral_re
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
    simp only [RCLike.re_to_complex] at hre
    rw [hre]
    have h2pi_c : (1 / (2 * Real.pi : ℂ)) ≠ 0 :=
      one_div_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hz := (mul_eq_zero.mp hr_avg_zero).resolve_left h2pi_c
    rw [hz, Complex.zero_re]
  have h1r_avg :
      (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖1 + rFun α (circlePt 1 θ)‖ ^ 2) = 2 := by
    have hr_cont : Continuous (fun θ : ℝ => rFun α (circlePt 1 θ)) :=
      hr_diff.continuousOn.comp_continuous (continuous_circlePt 1)
        (fun θ => by rw [Metric.mem_ball, dist_zero_right, norm_circlePt zero_le_one θ]; exact hR)
    have hexp_norm : ∀ θ : ℝ, ‖1 + rFun α (circlePt 1 θ)‖ ^ 2 = 2 + 2 * (rFun α (circlePt 1 θ)).re := by
      intro θ
      have hr1 : ‖rFun α (circlePt 1 θ)‖ = 1 :=
        norm_rFun_circle hn α hinj hα hbn (norm_circlePt zero_le_one θ)
      have hsq : ‖1 + rFun α (circlePt 1 θ)‖ ^ 2 =
          1 + ‖rFun α (circlePt 1 θ)‖ ^ 2 + 2 * (rFun α (circlePt 1 θ)).re := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add]
        simp
      rw [hsq, hr1]
      ring
    simp_rw [hexp_norm]
    have hi_re : IntervalIntegrable (fun θ : ℝ => 2 * (rFun α (circlePt 1 θ)).re)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Complex.continuous_re.comp hr_cont)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add intervalIntegrable_const hi_re,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul, hr_re_zero, mul_zero, add_zero]
    field_simp [h2pi.ne']
  have hB_avg :
      (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖bFun α (circlePt 1 θ)‖ ^ 2) = A := by
    have hb_eq : ∀ θ : ℝ, bFun α (circlePt 1 θ) =
        ∑ k ∈ Finset.range (n + 1), bCoeff α k * (circlePt 1 θ) ^ k :=
      fun θ => bFun_eq_sum_bCoeff α (circlePt 1 θ)
    simp_rw [hb_eq]
    exact poly_circle_l2_eq (bCoeff α) n
  have hpt :
      ∀ θ : ℝ,
        Real.log (A / 2) * ‖bFun α (circlePt 1 θ)‖ ^ 2 +
            (‖bFun α (circlePt 1 θ)‖ ^ 2 - (A / 2) * ‖1 + rFun α (circlePt 1 θ)‖ ^ 2) ≤
          ‖bFun α (circlePt 1 θ)‖ ^ 2 * Real.log (‖qFun α (circlePt 1 θ)‖ ^ 2) := by
    intro θ
    let z : ℂ := circlePt 1 θ
    have hz1 : ‖z‖ = 1 := norm_circlePt zero_le_one θ
    have hqz_ne : qFun α z ≠ 0 := qFun_ne_zero_closedBall hn α hinj hα hbn z
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hz1.le)
    let u : ℝ := ‖qFun α z‖ ^ 2
    have hu_pos : 0 < u := by
      have : 0 < ‖qFun α z‖ := norm_pos_iff.mpr hqz_ne
      dsimp [u]; positivity
    have hlog_ineq : Real.log ((A / 2) / u) ≤ (A / 2) / u - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hc_pos hu_pos)
    rw [Real.log_div hc_pos.ne' hu_pos.ne'] at hlog_ineq
    have hulog : Real.log (A / 2) * u + (u - A / 2) ≤ u * Real.log u := by
      have hmul := mul_le_mul_of_nonpos_left hlog_ineq (show -u ≤ 0 by linarith)
      have hdiv_cancel : (-u) * ((A / 2) / u - 1) = u - A / 2 := by
        field_simp [hu_pos.ne']; ring
      nlinarith
    have hB_fac : bFun α z = qFun α z * (1 + rFun α z) := by
      rw [bFun_eq_qFun_add_qStarFun (by omega) α z]
      unfold rFun
      field_simp [hqz_ne]
    have hB_norm : ‖bFun α z‖ ^ 2 = u * ‖1 + rFun α z‖ ^ 2 := by
      rw [hB_fac, norm_mul, mul_pow]
    have hw_nn : 0 ≤ ‖1 + rFun α z‖ ^ 2 := sq_nonneg _
    have hmul_w := mul_le_mul_of_nonneg_right hulog hw_nn
    change Real.log (A / 2) * ‖bFun α z‖ ^ 2 +
        (‖bFun α z‖ ^ 2 - (A / 2) * ‖1 + rFun α z‖ ^ 2) ≤
      ‖bFun α z‖ ^ 2 * Real.log u
    rw [hB_norm]
    linarith
  have hb_cont : Continuous (fun θ : ℝ => ‖bFun α (circlePt 1 θ)‖ ^ 2) :=
    (((differentiable_bFun α).continuous.comp (continuous_circlePt 1)).norm).pow 2
  have hq_cont : Continuous (fun θ : ℝ => ‖qFun α (circlePt 1 θ)‖ ^ 2) :=
    (((differentiable_qFun α).continuous.comp (continuous_circlePt 1)).norm).pow 2
  have hr_cont : Continuous (fun θ : ℝ => ‖1 + rFun α (circlePt 1 θ)‖ ^ 2) := by
    have hc : Continuous (fun θ : ℝ => rFun α (circlePt 1 θ)) :=
      hr_diff.continuousOn.comp_continuous (continuous_circlePt 1)
        (fun θ => by rw [Metric.mem_ball, dist_zero_right, norm_circlePt zero_le_one θ]; exact hR)
    exact ((continuous_const.add hc).norm).pow 2
  have hlogq_cont : Continuous (fun θ : ℝ => Real.log (‖qFun α (circlePt 1 θ)‖ ^ 2)) := by
    refine Continuous.log hq_cont fun θ => ?_
    have hne := qFun_ne_zero_closedBall hn α hinj hα hbn (circlePt 1 θ)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using (norm_circlePt zero_le_one θ).le)
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hlhs_cont :
      Continuous (fun θ : ℝ =>
        Real.log (A / 2) * ‖bFun α (circlePt 1 θ)‖ ^ 2 +
          (‖bFun α (circlePt 1 θ)‖ ^ 2 - (A / 2) * ‖1 + rFun α (circlePt 1 θ)‖ ^ 2)) :=
    (continuous_const.mul hb_cont).add (hb_cont.sub (continuous_const.mul hr_cont))
  have hrhs_cont :
      Continuous (fun θ : ℝ =>
        ‖bFun α (circlePt 1 θ)‖ ^ 2 * Real.log (‖qFun α (circlePt 1 θ)‖ ^ 2)) :=
    hb_cont.mul hlogq_cont
  have hint_mono :=
    intervalIntegral.integral_mono (μ := MeasureTheory.volume) h2pi.le
      (hlhs_cont.intervalIntegrable _ _) (hrhs_cont.intervalIntegrable _ _) hpt
  have hint_lhs :
      (1 / (2 * Real.pi)) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Real.log (A / 2) * ‖bFun α (circlePt 1 θ)‖ ^ 2 +
            (‖bFun α (circlePt 1 θ)‖ ^ 2 - (A / 2) * ‖1 + rFun α (circlePt 1 θ)‖ ^ 2))) =
        A * Real.log (A / 2) := by
    have hi1 : IntervalIntegrable (fun θ : ℝ => Real.log (A / 2) * ‖bFun α (circlePt 1 θ)‖ ^ 2)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul hb_cont).intervalIntegrable 0 (2 * Real.pi)
    have hi2 : IntervalIntegrable (fun θ : ℝ => ‖bFun α (circlePt 1 θ)‖ ^ 2)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      hb_cont.intervalIntegrable 0 (2 * Real.pi)
    have hi3 : IntervalIntegrable (fun θ : ℝ => (A / 2) * ‖1 + rFun α (circlePt 1 θ)‖ ^ 2)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul hr_cont).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_add hi1 (hi2.sub hi3),
      intervalIntegral.integral_sub hi2 hi3,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hB1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖bFun α (circlePt 1 θ)‖ ^ 2 = (2 * Real.pi) * A := by
      have := hB_avg; field_simp [h2pi.ne'] at this; linarith
    have hr1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖1 + rFun α (circlePt 1 θ)‖ ^ 2 = (2 * Real.pi) * 2 := by
      have := h1r_avg; field_simp [h2pi.ne'] at this; linarith
    rw [hB1, hr1]
    field_simp [h2pi.ne']
    ring
  calc
    A * Real.log (A / 2) = _ := hint_lhs.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hint_mono (by positivity)

/-! ## Bessel inequality, weighted truncation contraction, and logarithm truncation -/

/-- Bessel's inequality on the unit circle `C(0, 1)` for any function holomorphic on `ball 0 R` (`R > 1`). -/
lemma bessel_circle_one
    {F : ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hF : DifferentiableOn ℂ F (Metric.ball 0 R)) (d : ℕ) :
    (∑ j ∈ Finset.range (d + 1), ‖taylorCoeff F j‖ ^ 2) ≤
      (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (circlePt 1 θ)‖ ^ 2) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let T : ℂ → ℂ := fun z => ∑ j ∈ Finset.range (d + 1), taylorCoeff F j * z ^ j
  have hT_diff : DifferentiableOn ℂ T (Metric.ball 0 R) := by
    refine DifferentiableOn.fun_sum fun j _ => ?_
    have he : (fun z => taylorCoeff F j * z ^ j) = (fun _ => taylorCoeff F j) * (id ^ j) := rfl
    rw [he]; exact (differentiableOn_const _).mul (differentiableOn_id.pow j)
  have hFT_cont : Continuous (fun θ : ℝ => F (circlePt 1 θ) - T (circlePt 1 θ)) := by
    have hFc : Continuous (fun θ : ℝ => F (circlePt 1 θ)) :=
      hF.continuousOn.comp_continuous (continuous_circlePt 1)
        (fun θ => by rw [Metric.mem_ball, dist_zero_right, norm_circlePt zero_le_one θ]; exact hR)
    have hTc : Continuous (fun θ : ℝ => T (circlePt 1 θ)) :=
      hT_diff.continuousOn.comp_continuous (continuous_circlePt 1)
        (fun θ => by rw [Metric.mem_ball, dist_zero_right, norm_circlePt zero_le_one θ]; exact hR)
    exact hFc.sub hTc
  have hFc : Continuous (fun θ : ℝ => F (circlePt 1 θ)) :=
    hF.continuousOn.comp_continuous (continuous_circlePt 1)
      (fun θ => by rw [Metric.mem_ball, dist_zero_right, norm_circlePt zero_le_one θ]; exact hR)
  have hTc : Continuous (fun θ : ℝ => T (circlePt 1 θ)) :=
    hT_diff.continuousOn.comp_continuous (continuous_circlePt 1)
      (fun θ => by rw [Metric.mem_ball, dist_zero_right, norm_circlePt zero_le_one θ]; exact hR)
  -- Orthogonality: `(1 / (2π)) * ∫ (F - T) * conj(T) = 0` because `taylorCoeff (F - T) j = 0` for `j ≤ d`!
  have horth_j :
      ∀ j ∈ Finset.range (d + 1),
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (F (circlePt 1 θ) - T (circlePt 1 θ)) *
            starRingEnd ℂ (taylorCoeff F j * (circlePt 1 θ) ^ j)) = 0 := by
    intro j hj
    have hj_le : j ≤ d := by have := Finset.mem_range.mp hj; omega
    have htc_T : taylorCoeff T j = taylorCoeff F j := by
      have hT2 : DifferentiableOn ℂ T (Metric.ball 0 2) := by
        refine DifferentiableOn.fun_sum fun k _ => ?_
        have he : (fun z => taylorCoeff F k * z ^ k) = (fun _ => taylorCoeff F k) * (id ^ k) := rfl
        rw [he]; exact (differentiableOn_const _).mul (differentiableOn_id.pow k)
      dsimp [T]
      rw [taylorCoeff_poly_sum (taylorCoeff F) d j]
      simp [hj_le]
    have htc_sub : taylorCoeff (fun z => F z - T z) j = 0 := by
      rw [taylorCoeff_sub_of_ball (by linarith : (0 : ℝ) < R) hF hT_diff j, htc_T, sub_self]
    rw [taylorCoeff_eq_circle_integral_of_ball
      (show DifferentiableOn ℂ (fun z => F z - T z) (Metric.ball 0 R) from hF.sub hT_diff)
      zero_lt_one hR j] at htc_sub
    have h2pi_c : (1 / (2 * Real.pi : ℂ)) ≠ 0 :=
      one_div_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hint0 := (mul_eq_zero.mp htc_sub).resolve_left h2pi_c
    have hrew :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (F (circlePt 1 θ) - T (circlePt 1 θ)) *
            starRingEnd ℂ (taylorCoeff F j * (circlePt 1 θ) ^ j)) =
          starRingEnd ℂ (taylorCoeff F j) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (F (circlePt 1 θ) - T (circlePt 1 θ)) *
                ((((1 : ℝ) : ℂ) ^ j)⁻¹ * Complex.exp (-(j : ℂ) * (θ : ℂ) * Complex.I)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [map_mul]
      have hexp_c :
          starRingEnd ℂ ((circlePt 1 θ) ^ j) =
            (((1 : ℝ) : ℂ) ^ j)⁻¹ * Complex.exp (-(j : ℂ) * (θ : ℂ) * Complex.I) := by
        unfold circlePt
        simp only [Complex.ofReal_one, one_mul, one_pow, inv_one, ← Complex.exp_nat_mul,
          ← Complex.exp_conj]
        congr 1
        simp only [map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [hexp_c]
      ring
    rw [hrew, hint0, mul_zero]
  have horth :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((F (circlePt 1 θ) - T (circlePt 1 θ)) * starRingEnd ℂ (T (circlePt 1 θ))).re) = 0 := by
    have hint_c :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (F (circlePt 1 θ) - T (circlePt 1 θ)) * starRingEnd ℂ (T (circlePt 1 θ))) = 0 := by
      have hsum_eq :
          (fun θ : ℝ => (F (circlePt 1 θ) - T (circlePt 1 θ)) * starRingEnd ℂ (T (circlePt 1 θ))) =
            fun θ : ℝ => ∑ j ∈ Finset.range (d + 1),
              (F (circlePt 1 θ) - T (circlePt 1 θ)) *
                starRingEnd ℂ (taylorCoeff F j * (circlePt 1 θ) ^ j) := by
        funext θ; dsimp [T]; rw [map_sum, Finset.mul_sum]
      rw [hsum_eq, intervalIntegral.integral_finsetSum]
      · exact Finset.sum_eq_zero horth_j
      · intro j _
        have hjc : Continuous (fun θ : ℝ =>
            (F (circlePt 1 θ) - T (circlePt 1 θ)) *
              starRingEnd ℂ (taylorCoeff F j * (circlePt 1 θ) ^ j)) :=
          hFT_cont.mul (Complex.continuous_conj.comp (continuous_const.mul ((continuous_circlePt 1).pow j)))
        exact hjc.intervalIntegrable _ _
    have hprod_int : IntervalIntegrable
        (fun θ : ℝ => (F (circlePt 1 θ) - T (circlePt 1 θ)) * starRingEnd ℂ (T (circlePt 1 θ)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (hFT_cont.mul (Complex.continuous_conj.comp hTc)).intervalIntegrable 0 (2 * Real.pi)
    have hre := intervalIntegral.intervalIntegral_re hprod_int
    simp only [RCLike.re_to_complex] at hre
    rw [hre, hint_c, Complex.zero_re]
  have hpt :
      ∀ θ : ℝ,
        ‖T (circlePt 1 θ)‖ ^ 2 +
            2 * ((F (circlePt 1 θ) - T (circlePt 1 θ)) * starRingEnd ℂ (T (circlePt 1 θ))).re ≤
          ‖F (circlePt 1 θ)‖ ^ 2 := by
    intro θ
    let u := F (circlePt 1 θ) - T (circlePt 1 θ)
    let v := T (circlePt 1 θ)
    have hF_uv : F (circlePt 1 θ) = u + v := by dsimp [u, v]; ring
    have hexp : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (u * starRingEnd ℂ v).re := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    change ‖v‖ ^ 2 + 2 * (u * starRingEnd ℂ v).re ≤ ‖F (circlePt 1 θ)‖ ^ 2
    rw [hF_uv, hexp]
    have : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
    linarith
  have hi1 : IntervalIntegrable (fun θ : ℝ => ‖T (circlePt 1 θ)‖ ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) := (hTc.norm.pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ : ℝ => 2 * ((F (circlePt 1 θ) - T (circlePt 1 θ)) * starRingEnd ℂ (T (circlePt 1 θ))).re)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul
      (Complex.continuous_re.comp (hFT_cont.mul (Complex.continuous_conj.comp hTc)))).intervalIntegrable _ _
  have hiF : IntervalIntegrable (fun θ : ℝ => ‖F (circlePt 1 θ)‖ ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) := (hFc.norm.pow 2).intervalIntegrable _ _
  have hint_le := intervalIntegral.integral_mono (μ := MeasureTheory.volume) h2pi.le (hi1.add hi2) hiF hpt
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    horth, mul_zero, add_zero] at hint_le
  have hT_parseval :
      (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖T (circlePt 1 θ)‖ ^ 2) =
        ∑ j ∈ Finset.range (d + 1), ‖taylorCoeff F j‖ ^ 2 :=
    poly_circle_l2_eq (taylorCoeff F) d
  rw [← hT_parseval]
  exact mul_le_mul_of_nonneg_left hint_le (by positivity)

/-- Truncated `H^2` contraction under multiplication by a unimodular boundary function `φ`
holomorphic on `ball 0 R` (`R > 1`): `∑_{j=0}^d ‖taylorCoeff (φ * g) j‖^2 ≤ ∑_{j=0}^d ‖taylorCoeff g j‖^2`. -/
lemma trunc_l2_mul_contraction
    {φ g : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 R))
    (hφ_circle : ∀ z : ℂ, ‖z‖ = 1 → ‖φ z‖ = 1)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (d : ℕ) :
    (∑ j ∈ Finset.range (d + 1), ‖taylorCoeff (fun z => φ z * g z) j‖ ^ 2) ≤
      ∑ j ∈ Finset.range (d + 1), ‖taylorCoeff g j‖ ^ 2 := by
  let Pg : ℂ → ℂ := fun z => ∑ k ∈ Finset.range (d + 1), taylorCoeff g k * z ^ k
  have hPg : DifferentiableOn ℂ Pg (Metric.ball 0 R) := by
    refine DifferentiableOn.fun_sum fun k _ => ?_
    have he : (fun z => taylorCoeff g k * z ^ k) = (fun _ => taylorCoeff g k) * (id ^ k) := rfl
    rw [he]; exact (differentiableOn_const _).mul (differentiableOn_id.pow k)
  have hφg : DifferentiableOn ℂ (fun z => φ z * g z) (Metric.ball 0 R) := hφ.mul hg
  have hφPg : DifferentiableOn ℂ (fun z => φ z * Pg z) (Metric.ball 0 R) := hφ.mul hPg
  -- `φ * g` and `φ * Pg` have identical Taylor coefficients of order `j ≤ d`!
  have htc_match :
      ∀ j ∈ Finset.range (d + 1),
        taylorCoeff (fun z => φ z * g z) j = taylorCoeff (fun z => φ z * Pg z) j := by
    intro j hj
    have hj_lt : j < d + 1 := Finset.mem_range.mp hj
    obtain ⟨Cg, hCg0, hCg⟩ :=
      taylor_truncation_remainder_ball (hg.mono (Metric.ball_subset_ball hR.le)) d
    have hφ_cb : ContinuousOn φ (Metric.closedBall 0 (1 / 2)) :=
      hφ.continuousOn.mono (Metric.closedBall_subset_ball (by linarith))
    obtain ⟨z_max, _, hz_max⟩ :=
      (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_isMaxOn
        ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ (continuous_norm.comp_continuousOn hφ_cb)
    let Mφ : ℝ := max 0 ‖φ z_max‖
    have hdiff0 : taylorCoeff (fun z => φ z * g z - φ z * Pg z) j = 0 := by
      refine taylorCoeff_eq_zero_of_norm_le_pow (by linarith : (0 : ℝ) < R) (hφg.sub hφPg)
        (C := Mφ * Cg) (δ := 1 / 4) (by positivity) (by norm_num) (by linarith) ?_ hj_lt
      intro z hz
      change ‖φ z * g z - φ z * Pg z‖ ≤ (Mφ * Cg) * ‖z‖ ^ (d + 1)
      rw [← mul_sub, norm_mul]
      have hz_half : z ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hφ_le : ‖φ z‖ ≤ Mφ := le_trans (hz_max hz_half) (le_max_right 0 _)
      have hg_le : ‖g z - Pg z‖ ≤ Cg * ‖z‖ ^ (d + 1) := hCg z hz
      calc
        ‖φ z‖ * ‖g z - Pg z‖ ≤ Mφ * (Cg * ‖z‖ ^ (d + 1)) :=
          mul_le_mul hφ_le hg_le (norm_nonneg _) (le_max_left 0 _)
        _ = (Mφ * Cg) * ‖z‖ ^ (d + 1) := by ring
    have hsub := taylorCoeff_sub_of_ball (by linarith : (0 : ℝ) < R) hφg hφPg j
    rw [hdiff0] at hsub
    exact sub_eq_zero.mp hsub.symm
  have hsum_eq :
      (∑ j ∈ Finset.range (d + 1), ‖taylorCoeff (fun z => φ z * g z) j‖ ^ 2) =
        ∑ j ∈ Finset.range (d + 1), ‖taylorCoeff (fun z => φ z * Pg z) j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j hj => by rw [htc_match j hj]
  rw [hsum_eq]
  have hbessel := bessel_circle_one hR hφPg d
  have hcircle_eq :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖φ (circlePt 1 θ) * Pg (circlePt 1 θ)‖ ^ 2) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Pg (circlePt 1 θ)‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [norm_mul, hφ_circle _ (norm_circlePt zero_le_one θ), one_mul]
  rw [hcircle_eq] at hbessel
  exact hbessel.trans_eq (poly_circle_l2_eq (taylorCoeff g) d)

/-- Taylor coefficients of `Complex.log (1 + w)` on `Metric.ball 0 1`. -/
lemma differentiableOn_log_one_add :
    DifferentiableOn ℂ (fun w : ℂ => Complex.log (1 + w)) (Metric.ball 0 1) := by
  intro w hw
  have hw_lt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hre_pos : 0 < (1 + w).re := by
    have habs : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    have := (abs_le.mp habs).1
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hslit : 1 + w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos)
  exact ((Complex.hasDerivAt_log hslit).comp w
    ((hasDerivAt_const w (1 : ℂ)).add (hasDerivAt_id w))).differentiableAt.differentiableWithinAt

lemma taylorCoeff_log_one_add_zero :
    taylorCoeff (fun w : ℂ => Complex.log (1 + w)) 0 = 0 := by
  rw [taylorCoeff_zero]
  simp

lemma taylorCoeff_log_one_add_succ (k : ℕ) :
    taylorCoeff (fun w : ℂ => Complex.log (1 + w)) (k + 1) =
      (-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ) := by
  let L : ℂ → ℂ := fun w => Complex.log (1 + w)
  have hL : DifferentiableOn ℂ L (Metric.ball 0 1) := differentiableOn_log_one_add
  have hdL : DifferentiableOn ℂ (deriv L) (Metric.ball 0 1) := hL.deriv Metric.isOpen_ball
  have hwdL : DifferentiableOn ℂ (fun w => w * deriv L w) (Metric.ball 0 1) := by
    have he : (fun w => w * deriv L w) = id * deriv L := rfl
    rw [he]; exact differentiableOn_id.mul hdL
  have hode : Set.EqOn (fun w => deriv L w + w * deriv L w) (fun _ => (1 : ℂ)) (Metric.ball 0 1) := by
    intro w hw
    have hw_lt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hre_pos : 0 < (1 + w).re := by
      have := (abs_le.mp (Complex.abs_re_le_norm w)).1
      simp only [Complex.add_re, Complex.one_re]; linarith
    have hslit : 1 + w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos)
    have hd : HasDerivAt L ((1 + w)⁻¹) w := by
      have h1 := (Complex.hasDerivAt_log hslit).comp w
        ((hasDerivAt_const w (1 : ℂ)).add (hasDerivAt_id w))
      have he : L = Complex.log ∘ ((fun _ : ℂ => (1 : ℂ)) + id) := rfl
      rw [he]
      exact h1.congr_deriv (by simp)
    have hne : 1 + w ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre_pos; linarith
    dsimp only
    rw [hd.deriv]
    calc
      (1 + w)⁻¹ + w * (1 + w)⁻¹ = (1 + w) * (1 + w)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hne
  induction k with
  | zero =>
    have htc := taylorCoeff_eq_of_eqOn_ball hode 0
    rw [taylorCoeff_add_of_ball zero_lt_one hdL hwdL 0, taylorCoeff_mul_id_zero, add_zero,
      taylorCoeff_deriv, taylorCoeff_zero] at htc
    simpa [L] using htc
  | succ k ih =>
    have htc := taylorCoeff_eq_of_eqOn_ball hode (k + 1)
    rw [taylorCoeff_add_of_ball zero_lt_one hdL hwdL (k + 1),
      taylorCoeff_mul_id hdL k, taylorCoeff_deriv L (k + 1), taylorCoeff_deriv L k] at htc
    have hconst0 : taylorCoeff (fun _ : ℂ => (1 : ℂ)) (k + 1) = 0 := by
      unfold taylorCoeff; rw [iteratedDeriv_const]; simp
    rw [hconst0] at htc
    change taylorCoeff L (k + 2) = _
    change taylorCoeff L (k + 1) = _ at ih
    rw [ih] at htc
    have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk2_ne : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcancel : (((k + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ))) = (-1 : ℂ) ^ k :=
      mul_div_cancel₀ _ hk1_ne
    rw [hcancel] at htc
    rw [eq_div_iff hk2_ne, pow_succ]
    linear_combination htc


/-! ## Self-inversive circle pairing and eight-atom entropy remainder bound -/

lemma norm_bCoeff_top {n : ℕ} (α : Fin n → ℂ) (hα : ∀ j : Fin n, ‖α j‖ = 1) :
    ‖bCoeff α n‖ = 1 := by
  rw [bCoeff_top, norm_prod]
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin n)), ‖-α j‖ = (1 : ℝ) := by
    intro j _; rw [norm_neg, hα j]
  rw [Finset.prod_congr rfl h1, Finset.prod_const_one]

lemma bFun_circle_reflect_general
    {n : ℕ} (α : Fin n → ℂ) (hα : ∀ j : Fin n, ‖α j‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) :
    z ^ n * starRingEnd ℂ (bFun α z) = starRingEnd ℂ (bCoeff α n) * bFun α z := by
  have hzz : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  unfold bFun
  rw [bCoeff_top, map_prod, map_prod]
  have hzn : z ^ n = ∏ _i : Fin n, z := by simp
  rw [hzn, ← Finset.prod_mul_distrib]
  have hfac :
      (∏ i : Fin n, z * starRingEnd ℂ (1 - α i * z)) =
        ∏ i : Fin n, (starRingEnd ℂ (-α i)) * (1 - α i * z) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hai : α i * starRingEnd ℂ (α i) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hα i]; norm_num
    simp only [map_sub, map_one, map_mul, map_neg]
    calc
      z * (1 - starRingEnd ℂ (α i) * starRingEnd ℂ z)
          = z - starRingEnd ℂ (α i) * (z * starRingEnd ℂ z) := by ring
      _ = z - starRingEnd ℂ (α i) := by rw [hzz, mul_one]
      _ = z * (α i * starRingEnd ℂ (α i)) - starRingEnd ℂ (α i) := by rw [hai, mul_one]
      _ = (-starRingEnd ℂ (α i)) * (1 - α i * z) := by ring
  rw [hfac, Finset.prod_mul_distrib]

/-- Middle Taylor coefficient `[z^n] (B(z)^2) = b_n * ∑_{k=0}^n ‖b_k‖^2` for any unit-root polynomial `B`. -/
lemma taylorCoeff_bFun_sq_general
    {n : ℕ} (α : Fin n → ℂ) (hα : ∀ j : Fin n, ‖α j‖ = 1) :
    taylorCoeff (fun z => (bFun α z) ^ 2) n =
      bCoeff α n * ((∑ k ∈ Finset.range (n + 1), ‖bCoeff α k‖ ^ 2 : ℝ) : ℂ) := by
  have hd : DifferentiableOn ℂ (fun z => (bFun α z) ^ 2) (Metric.ball 0 2) :=
    ((differentiable_bFun α).pow 2).differentiableOn
  rw [taylorCoeff_eq_circle_integral_of_ball hd zero_lt_one one_lt_two n]
  have hbn1 : bCoeff α n * starRingEnd ℂ (bCoeff α n) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_bCoeff_top α hα]; norm_num
  have hrew :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (bFun α (circlePt 1 θ)) ^ 2 *
            ((((1 : ℝ) : ℂ) ^ n)⁻¹ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I))) =
        bCoeff α n *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    let z := circlePt 1 θ
    have hz : ‖z‖ = 1 := norm_circlePt zero_le_one θ
    have href := bFun_circle_reflect_general α hα hz
    have hzn_exp : z ^ n * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) = 1 := by
      dsimp [z, circlePt]
      simp only [one_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      have : (n : ℂ) * ((θ : ℂ) * Complex.I) + -(n : ℂ) * (θ : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero]
    have hmul :
        (bFun α z) ^ 2 = bCoeff α n * z ^ n * ((‖bFun α z‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : ((‖bFun α z‖ ^ 2 : ℝ) : ℂ) = bFun α z * starRingEnd ℂ (bFun α z) := by
        simpa [Complex.normSq_eq_norm_sq] using (Complex.mul_conj (bFun α z)).symm
      exact (calc
        bCoeff α n * z ^ n * ((‖bFun α z‖ ^ 2 : ℝ) : ℂ)
            = bCoeff α n * bFun α z * (z ^ n * starRingEnd ℂ (bFun α z)) := by rw [h1]; ring
        _ = (bCoeff α n * starRingEnd ℂ (bCoeff α n)) * (bFun α z) ^ 2 := by rw [href]; ring
        _ = (bFun α z) ^ 2 := by rw [hbn1, one_mul]).symm
    change (bFun α z) ^ 2 * ((((1 : ℝ) : ℂ) ^ n)⁻¹ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)) =
      bCoeff α n * ((‖bFun α z‖ ^ 2 : ℝ) : ℂ)
    simp only [Complex.ofReal_one, one_pow, inv_one, one_mul]
    calc
      (bFun α z) ^ 2 * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)
          = bCoeff α n * ((‖bFun α z‖ ^ 2 : ℝ) : ℂ) *
              (z ^ n * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)) := by rw [hmul]; ring
      _ = bCoeff α n * ((‖bFun α z‖ ^ 2 : ℝ) : ℂ) := by rw [hzn_exp, mul_one]
  rw [hrew]
  have hcast :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ)) =
        ((∫ θ in (0 : ℝ)..(2 * Real.pi), ‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  have havg :
      (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖bFun α (circlePt 1 θ)‖ ^ 2) =
        ∑ k ∈ Finset.range (n + 1), ‖bCoeff α k‖ ^ 2 := by
    have hb_eq : ∀ θ : ℝ, bFun α (circlePt 1 θ) =
        ∑ k ∈ Finset.range (n + 1), bCoeff α k * (circlePt 1 θ) ^ k :=
      fun θ => bFun_eq_sum_bCoeff α (circlePt 1 θ)
    simp_rw [hb_eq]
    exact poly_circle_l2_eq (bCoeff α) n
  rw [hcast, ← havg]
  push_cast
  ring

/-- Self-inversive circle pairing: when `b_n = 1`, integrating `‖B(e^{iθ})‖^2 * G(e^{iθ})` on the unit circle
extracts the exact `n`-th Taylor coefficient of `B(z)^2 * G(z)`. -/
lemma bFun_norm_sq_integral_eq_taylorCoeff
    {n : ℕ} (α : Fin n → ℂ) (hα : ∀ j : Fin n, ‖α j‖ = 1) (hbn : bCoeff α n = 1)
    {G : ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hG : DifferentiableOn ℂ G (Metric.ball 0 R)) :
    (1 / (2 * Real.pi : ℂ)) *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * G (circlePt 1 θ)) =
      taylorCoeff (fun z => (bFun α z) ^ 2 * G z) n := by
  have hBG : DifferentiableOn ℂ (fun z => (bFun α z) ^ 2 * G z) (Metric.ball 0 R) :=
    (((differentiable_bFun α).pow 2).differentiableOn).mul hG
  rw [taylorCoeff_eq_circle_integral_of_ball hBG zero_lt_one hR n]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  let z := circlePt 1 θ
  have hz : ‖z‖ = 1 := norm_circlePt zero_le_one θ
  have href := bFun_circle_reflect_general α hα hz
  rw [hbn, map_one, one_mul] at href
  have hzn_exp : z ^ n * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) = 1 := by
    dsimp [z, circlePt]
    simp only [one_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have : (n : ℂ) * ((θ : ℂ) * Complex.I) + -(n : ℂ) * (θ : ℂ) * Complex.I = 0 := by ring
    rw [this, Complex.exp_zero]
  have h1 : ((‖bFun α z‖ ^ 2 : ℝ) : ℂ) = bFun α z * starRingEnd ℂ (bFun α z) := by
    simpa [Complex.normSq_eq_norm_sq] using (Complex.mul_conj (bFun α z)).symm
  change ((‖bFun α z‖ ^ 2 : ℝ) : ℂ) * G z =
    ((bFun α z) ^ 2 * G z) * ((((1 : ℝ) : ℂ) ^ n)⁻¹ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I))
  simp only [Complex.ofReal_one, one_pow, inv_one, one_mul]
  calc
    ((‖bFun α z‖ ^ 2 : ℝ) : ℂ) * G z
        = ((‖bFun α z‖ ^ 2 : ℝ) : ℂ) * G z *
            (z ^ n * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)) := by rw [hzn_exp, mul_one]
    _ = bFun α z * (z ^ n * starRingEnd ℂ (bFun α z)) * G z *
          Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by rw [h1]; ring
    _ = ((bFun α z) ^ 2 * G z) * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by rw [href]; ring

/-- Weighted `H^2` semi-norm `S_8(g) = ∑_{j=1}^7 ((8 - j) / j) * ‖g_j‖^2` for `n = 8`. -/
noncomputable def sNorm8 (g : ℂ → ℂ) : ℝ :=
  ∑ j ∈ Finset.Icc (1 : ℕ) 7, ((8 - (j : ℝ)) / (j : ℝ)) * ‖taylorCoeff g j‖ ^ 2

/-- Intermediate-coefficient deficit `Γ_8(α) = ∑_{j=1}^7 (j (8 - j) / 64) * ‖b_j‖^2`. -/
noncomputable def gamma8 (α : Fin 8 → ℂ) : ℝ :=
  ∑ j ∈ Finset.Icc (1 : ℕ) 7, (((j : ℝ) * (8 - (j : ℝ))) / 64) * ‖bCoeff α j‖ ^ 2

/-- Moment `M_k = (1 / (2π)) ∫_0^{2π} r(e^{iθ})^k ‖q(e^{iθ})‖^2 dθ` for `n = 8`. -/
noncomputable def mMoment8 (α : Fin 8 → ℂ) (k : ℕ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (rFun α (circlePt 1 θ)) ^ k * ((‖qFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ)

lemma sNorm8_mul_contraction
    {φ g : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 R))
    (hφ_circle : ∀ z : ℂ, ‖z‖ = 1 → ‖φ z‖ = 1)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hg0 : g 0 = 0) :
    sNorm8 (fun z => φ z * g z) ≤ sNorm8 g := by
  have hφg0 : taylorCoeff (fun z => φ z * g z) 0 = 0 := by
    rw [taylorCoeff_zero, hg0, mul_zero]
  have htc_g0 : taylorCoeff g 0 = 0 := by rw [taylorCoeff_zero, hg0]
  have hc1 := trunc_l2_mul_contraction hR hφ hφ_circle hg 1
  have hc2 := trunc_l2_mul_contraction hR hφ hφ_circle hg 2
  have hc3 := trunc_l2_mul_contraction hR hφ hφ_circle hg 3
  have hc4 := trunc_l2_mul_contraction hR hφ hφ_circle hg 4
  have hc5 := trunc_l2_mul_contraction hR hφ hφ_circle hg 5
  have hc6 := trunc_l2_mul_contraction hR hφ hφ_circle hg 6
  have hc7 := trunc_l2_mul_contraction hR hφ hφ_circle hg 7
  have hab :
      ∀ h : ℂ → ℂ, taylorCoeff h 0 = 0 →
        sNorm8 h =
          4 * (∑ j ∈ Finset.range 2, ‖taylorCoeff h j‖ ^ 2) +
          (4 / 3 : ℝ) * (∑ j ∈ Finset.range 3, ‖taylorCoeff h j‖ ^ 2) +
          (2 / 3 : ℝ) * (∑ j ∈ Finset.range 4, ‖taylorCoeff h j‖ ^ 2) +
          (2 / 5 : ℝ) * (∑ j ∈ Finset.range 5, ‖taylorCoeff h j‖ ^ 2) +
          (4 / 15 : ℝ) * (∑ j ∈ Finset.range 6, ‖taylorCoeff h j‖ ^ 2) +
          (4 / 21 : ℝ) * (∑ j ∈ Finset.range 7, ‖taylorCoeff h j‖ ^ 2) +
          (1 / 7 : ℝ) * (∑ j ∈ Finset.range 8, ‖taylorCoeff h j‖ ^ 2) := by
    intro h hh0
    unfold sNorm8
    have hIcc : (Finset.Icc (1 : ℕ) 7) = (Finset.range 7).map ⟨(· + 1), add_left_injective 1⟩ := by decide
    rw [hIcc, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, hh0, norm_zero, Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
    norm_num
    ring
  rw [hab _ hφg0, hab g htc_g0]
  linarith

lemma mMoment8_eq_sum_taylorCoeff
    (α : Fin 8 → ℂ) (hinj : Function.Injective α)
    (hα : ∀ j : Fin 8, ‖α j‖ = 1) (hbn : bCoeff α 8 = 1) (k : ℕ) :
    mMoment8 α k =
      ∑ j ∈ Finset.range 8,
        starRingEnd ℂ (qCoeff α j) * taylorCoeff (fun z => (rFun α z) ^ k * qFun α z) j := by
  obtain ⟨R, hR, hqR⟩ := exists_radius_gt_one_qFun_ne_zero (by decide) α hinj hα hbn
  have hr_diff : DifferentiableOn ℂ (rFun α) (Metric.ball 0 R) :=
    (differentiable_qStarFun α).differentiableOn.div (differentiable_qFun α).differentiableOn hqR
  have hrk_q : DifferentiableOn ℂ (fun z => (rFun α z) ^ k * qFun α z) (Metric.ball 0 R) :=
    (hr_diff.pow k).mul (differentiable_qFun α).differentiableOn
  have hr_cont : Continuous (fun θ : ℝ => (rFun α (circlePt 1 θ)) ^ k) :=
    ((hr_diff.pow k).continuousOn.comp_continuous (continuous_circlePt 1)
      (fun θ => by rw [Metric.mem_ball, dist_zero_right, norm_circlePt zero_le_one θ]; exact hR))
  have hq_cont : Continuous (fun θ : ℝ => qFun α (circlePt 1 θ)) :=
    (differentiable_qFun α).continuous.comp (continuous_circlePt 1)
  unfold mMoment8
  have hrew :
      (fun θ : ℝ => (rFun α (circlePt 1 θ)) ^ k * ((‖qFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ)) =
        fun θ : ℝ =>
          ∑ j ∈ Finset.range 8,
            starRingEnd ℂ (qCoeff α j) *
              (((rFun α (circlePt 1 θ)) ^ k * qFun α (circlePt 1 θ)) *
                ((((1 : ℝ) : ℂ) ^ j)⁻¹ * Complex.exp (-(j : ℂ) * (θ : ℂ) * Complex.I))) := by
    funext θ
    let z := circlePt 1 θ
    have h1 : ((‖qFun α z‖ ^ 2 : ℝ) : ℂ) = qFun α z * starRingEnd ℂ (qFun α z) := by
      simpa [Complex.normSq_eq_norm_sq] using (Complex.mul_conj (qFun α z)).symm
    have hconj_q :
        starRingEnd ℂ (qFun α z) =
          ∑ j ∈ Finset.range 8, starRingEnd ℂ (qCoeff α j) * starRingEnd ℂ (z ^ j) := by
      unfold qFun
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => map_mul (starRingEnd ℂ) (qCoeff α j) (z ^ j)
    change (rFun α z) ^ k * ((‖qFun α z‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range 8,
        starRingEnd ℂ (qCoeff α j) *
          (((rFun α z) ^ k * qFun α z) *
            ((((1 : ℝ) : ℂ) ^ j)⁻¹ * Complex.exp (-(j : ℂ) * (θ : ℂ) * Complex.I)))
    rw [h1, hconj_q, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hexp_c :
        starRingEnd ℂ (z ^ j) =
          (((1 : ℝ) : ℂ) ^ j)⁻¹ * Complex.exp (-(j : ℂ) * (θ : ℂ) * Complex.I) := by
      dsimp [z, circlePt]
      simp only [one_mul, one_pow, inv_one, ← Complex.exp_nat_mul,
        ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hexp_c]
    ring
  rw [hrew, intervalIntegral.integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, ← mul_assoc,
      mul_comm (1 / (2 * Real.pi : ℂ)) (starRingEnd ℂ (qCoeff α j)), mul_assoc,
      ← taylorCoeff_eq_circle_integral_of_ball hrk_q zero_lt_one hR j]
  · intro j _
    have hexp_cont : Continuous (fun θ : ℝ =>
        (((1 : ℝ) : ℂ) ^ j)⁻¹ * Complex.exp (-(j : ℂ) * (θ : ℂ) * Complex.I)) := by fun_prop
    exact (continuous_const.mul ((hr_cont.mul hq_cont).mul hexp_cont)).intervalIntegrable _ _

/-- Eight-atom quantitative entropy remainder lower bound (`I(1) ≥ A`, Xie Appendix B). -/
theorem remainder_part_eight_ge
    (α : Fin 8 → ℂ) (hinj : Function.Injective α)
    (hα : ∀ j : Fin 8, ‖α j‖ = 1) (hbn : bCoeff α 8 = 1) :
    (∑ k ∈ Finset.range 9, ‖bCoeff α k‖ ^ 2) ≤
      ∑ m ∈ Finset.Icc (1 : ℕ) 8,
        ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * 2 *
          ((1 / (2 * Real.pi : ℂ)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * (rFun α (circlePt 1 θ)) ^ m).re := by
  let A : ℝ := ∑ k ∈ Finset.range 9, ‖bCoeff α k‖ ^ 2
  obtain ⟨R, hR, hqR⟩ := exists_radius_gt_one_qFun_ne_zero (by decide) α hinj hα hbn
  have hr_diff : DifferentiableOn ℂ (rFun α) (Metric.ball 0 R) :=
    (differentiable_qStarFun α).differentiableOn.div (differentiable_qFun α).differentiableOn hqR
  have hr_circle : ∀ z : ℂ, ‖z‖ = 1 → ‖rFun α z‖ = 1 :=
    fun z hz => norm_rFun_circle (by decide) α hinj hα hbn hz
  have hterm_eq :
      ∀ m : ℕ, 1 ≤ m →
        (1 / (2 * Real.pi : ℂ)) *
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * (rFun α (circlePt 1 θ)) ^ m) =
          mMoment8 α (m - 1) + 2 * mMoment8 α m + mMoment8 α (m + 1) := by
    intro m hm
    have hr_c : Continuous (fun θ : ℝ => rFun α (circlePt 1 θ)) :=
      hr_diff.continuousOn.comp_continuous (continuous_circlePt 1)
        (fun θ => by rw [Metric.mem_ball, dist_zero_right, norm_circlePt zero_le_one θ]; exact hR)
    have hq_c : Continuous (fun θ : ℝ => ((‖qFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((((differentiable_qFun α).continuous.comp (continuous_circlePt 1)).norm).pow 2)
    have hi_a : ∀ k : ℕ, IntervalIntegrable
        (fun θ : ℝ => (rFun α (circlePt 1 θ)) ^ k * ((‖qFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      fun k => ((hr_c.pow k).mul hq_c).intervalIntegrable _ _
    have hpt :
        ∀ θ : ℝ,
          ((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * (rFun α (circlePt 1 θ)) ^ m =
            (rFun α (circlePt 1 θ)) ^ (m - 1) * ((‖qFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) +
              2 * ((rFun α (circlePt 1 θ)) ^ m * ((‖qFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ)) +
                (rFun α (circlePt 1 θ)) ^ (m + 1) * ((‖qFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) := by
      intro θ
      let z := circlePt 1 θ
      have hz1 : ‖z‖ = 1 := norm_circlePt zero_le_one θ
      have hqz_ne : qFun α z ≠ 0 := qFun_ne_zero_closedBall (by decide) α hinj hα hbn z
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hz1.le)
      have hB_fac : bFun α z = qFun α z * (1 + rFun α z) := by
        rw [bFun_eq_qFun_add_qStarFun (by decide) α z]
        unfold rFun; field_simp [hqz_ne]
      have hB_norm : ‖bFun α z‖ ^ 2 = ‖qFun α z‖ ^ 2 * ‖1 + rFun α z‖ ^ 2 := by
        rw [hB_fac, norm_mul, mul_pow]
      have hrr : rFun α z * starRingEnd ℂ (rFun α z) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hr_circle z hz1]; norm_num
      have h1r_c :
          ((‖1 + rFun α z‖ ^ 2 : ℝ) : ℂ) * rFun α z = 1 + 2 * rFun α z + (rFun α z) ^ 2 := by
        have hc : ((‖1 + rFun α z‖ ^ 2 : ℝ) : ℂ) =
            (1 + rFun α z) * starRingEnd ℂ (1 + rFun α z) := by
          simpa [Complex.normSq_eq_norm_sq] using (Complex.mul_conj (1 + rFun α z)).symm
        rw [hc, map_add, map_one]
        calc
          (1 + rFun α z) * (1 + starRingEnd ℂ (rFun α z)) * rFun α z
              = rFun α z + (rFun α z) ^ 2 +
                  (1 + rFun α z) * (rFun α z * starRingEnd ℂ (rFun α z)) := by ring
          _ = 1 + 2 * rFun α z + (rFun α z) ^ 2 := by rw [hrr]; ring
      have hpow_m : (rFun α z) ^ m = rFun α z * (rFun α z) ^ (m - 1) := by
        have hsub : m = m - 1 + 1 := (Nat.sub_add_cancel hm).symm
        conv_lhs => rw [hsub]
        rw [pow_succ']
      change ((‖bFun α z‖ ^ 2 : ℝ) : ℂ) * (rFun α z) ^ m =
        (rFun α z) ^ (m - 1) * ((‖qFun α z‖ ^ 2 : ℝ) : ℂ) +
          2 * ((rFun α z) ^ m * ((‖qFun α z‖ ^ 2 : ℝ) : ℂ)) +
            (rFun α z) ^ (m + 1) * ((‖qFun α z‖ ^ 2 : ℝ) : ℂ)
      rw [hB_norm, Complex.ofReal_mul]
      calc
        (((‖qFun α z‖ ^ 2 : ℝ) : ℂ) * ((‖1 + rFun α z‖ ^ 2 : ℝ) : ℂ)) * (rFun α z) ^ m
            = ((‖qFun α z‖ ^ 2 : ℝ) : ℂ) * (((‖1 + rFun α z‖ ^ 2 : ℝ) : ℂ) * rFun α z) *
                (rFun α z) ^ (m - 1) := by rw [hpow_m]; ring
        _ = ((‖qFun α z‖ ^ 2 : ℝ) : ℂ) * (1 + 2 * rFun α z + (rFun α z) ^ 2) *
              (rFun α z) ^ (m - 1) := by rw [h1r_c]
        _ = (rFun α z) ^ (m - 1) * ((‖qFun α z‖ ^ 2 : ℝ) : ℂ) +
              2 * ((rFun α z) ^ (m - 1 + 1) * ((‖qFun α z‖ ^ 2 : ℝ) : ℂ)) +
                (rFun α z) ^ (m - 1 + 2) * ((‖qFun α z‖ ^ 2 : ℝ) : ℂ) := by
              simp only [pow_add, pow_one]; ring
        _ = _ := by
              have h1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
              have h2 : m - 1 + 2 = m + 1 := by omega
              rw [h1, h2]
    simp_rw [hpt]
    rw [intervalIntegral.integral_add ((hi_a (m - 1)).add ((hi_a m).const_mul 2)) (hi_a (m + 1)),
      intervalIntegral.integral_add (hi_a (m - 1)) ((hi_a m).const_mul 2),
      intervalIntegral.integral_const_mul]
    unfold mMoment8
    ring
  have hM0 : (mMoment8 α 0).re = ∑ j ∈ Finset.range 8, ‖qCoeff α j‖ ^ 2 := by
    rw [mMoment8_eq_sum_taylorCoeff α hinj hα hbn 0]
    have hq_tc : ∀ j ∈ Finset.range 8,
        taylorCoeff (fun z => (rFun α z) ^ 0 * qFun α z) j = qCoeff α j := by
      intro j hj
      have hj_le : j ≤ 7 := by have := Finset.mem_range.mp hj; omega
      have hfun : (fun z => (rFun α z) ^ 0 * qFun α z) =
          fun z => ∑ k ∈ Finset.range 8, qCoeff α k * z ^ k := by
        funext z; simp [qFun]
      rw [hfun, taylorCoeff_poly_sum (qCoeff α) 7 j]
      simp [hj_le]
    have hsum :
        (∑ j ∈ Finset.range 8,
            starRingEnd ℂ (qCoeff α j) * taylorCoeff (fun z => (rFun α z) ^ 0 * qFun α z) j) =
          ∑ j ∈ Finset.range 8, ((‖qCoeff α j‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hq_tc j hj, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsum, Complex.re_sum]
    simp only [Complex.ofReal_re]
  have hsNorm_qStar : sNorm8 (qStarFun α) = gamma8 α := by
    unfold sNorm8 gamma8
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj7 : j ≤ 7 := (Finset.mem_Icc.mp hj).2
    have htc : taylorCoeff (qStarFun α) j = qStarCoeff α j := by
      have hfun : qStarFun α = fun z => ∑ k ∈ Finset.range 9, qStarCoeff α k * z ^ k := rfl
      rw [hfun, taylorCoeff_poly_sum (qStarCoeff α) 8 j]
      have : j ≤ 8 := by omega
      simp [this]
    rw [htc]
    unfold qStarCoeff
    simp only [Nat.cast_ofNat]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) / 8),
      mul_pow]
    have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hj_ne]
    norm_num
    ring
  have hdual_q :
      ∑ j ∈ Finset.Icc (1 : ℕ) 7, ((j : ℝ) / (8 - (j : ℝ))) * ‖qCoeff α j‖ ^ 2 = gamma8 α := by
    unfold gamma8
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj7 : j ≤ 7 := (Finset.mem_Icc.mp hj).2
    have h8j_pos : (0 : ℝ) < 8 - (j : ℝ) := by
      have : (j : ℝ) ≤ 7 := by exact_mod_cast hj7
      linarith
    have hsub_j : ((8 - j : ℕ) : ℝ) = 8 - (j : ℝ) := by
      simpa using (Nat.cast_sub (R := ℝ) (show j ≤ 8 by omega))
    unfold qCoeff
    simp only [Nat.cast_ofNat, hsub_j]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
    field_simp [h8j_pos.ne']
    norm_num
    ring
  have hM1 : (mMoment8 α 1).re = gamma8 α := by
    rw [mMoment8_eq_sum_taylorCoeff α hinj hα hbn 1]
    have heq_ball : Set.EqOn (fun z => (rFun α z) ^ 1 * qFun α z) (qStarFun α) (Metric.ball 0 R) := by
      intro z hz
      dsimp only
      rw [pow_one]
      unfold rFun
      exact div_mul_cancel₀ _ (hqR z hz)
    have htc_eq : ∀ j ∈ Finset.range 8,
        taylorCoeff (fun z => (rFun α z) ^ 1 * qFun α z) j = qStarCoeff α j := by
      intro j hj
      have hj8 : j ≤ 8 := by have := Finset.mem_range.mp hj; omega
      rw [taylorCoeff_eq_of_eqOn_ball (heq_ball.mono (Metric.ball_subset_ball hR.le)) j]
      have hfun : qStarFun α = fun z => ∑ k ∈ Finset.range 9, qStarCoeff α k * z ^ k := rfl
      rw [hfun, taylorCoeff_poly_sum (qStarCoeff α) 8 j]
      simp [hj8]
    have hsum :
        (∑ j ∈ Finset.range 8,
            starRingEnd ℂ (qCoeff α j) * taylorCoeff (fun z => (rFun α z) ^ 1 * qFun α z) j) =
          ∑ j ∈ Finset.range 8,
            ((((j : ℝ) * (8 - (j : ℝ))) / 64 * ‖bCoeff α j‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < 8 := Finset.mem_range.mp hj
      have hsub_j : ((8 - j : ℕ) : ℝ) = 8 - (j : ℝ) := by
        simpa using (Nat.cast_sub (R := ℝ) (show j ≤ 8 by omega))
      rw [htc_eq j hj]
      unfold qCoeff qStarCoeff
      simp only [Nat.cast_ofNat, hsub_j, map_mul, Complex.conj_ofReal]
      have hbb : starRingEnd ℂ (bCoeff α j) * bCoeff α j = ((‖bCoeff α j‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc
        (((8 - (j : ℝ)) / 8 : ℝ) : ℂ) * starRingEnd ℂ (bCoeff α j) *
            ((((j : ℝ) / 8 : ℝ) : ℂ) * bCoeff α j)
            = (((8 - (j : ℝ)) / 8 : ℝ) : ℂ) * (((j : ℝ) / 8 : ℝ) : ℂ) *
                (starRingEnd ℂ (bCoeff α j) * bCoeff α j) := by ring
        _ = ((((j : ℝ) * (8 - (j : ℝ))) / 64 * ‖bCoeff α j‖ ^ 2 : ℝ) : ℂ) := by
              rw [hbb]; push_cast; ring
    rw [hsum, Complex.re_sum]
    simp only [Complex.ofReal_re]
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    unfold gamma8
    have hIcc_eq : (Finset.Icc (1 : ℕ) 7) = (Finset.range 7).map ⟨(· + 1), add_left_injective 1⟩ := by
      decide
    rw [hIcc_eq, Finset.sum_map]
    rfl
  have hM_ge8 : ∀ k : ℕ, 8 ≤ k → mMoment8 α k = 0 := by
    intro k hk
    rw [mMoment8_eq_sum_taylorCoeff α hinj hα hbn k]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_lt : j < 8 := Finset.mem_range.mp hj
    have hrQ_diff : DifferentiableOn ℂ (rQuotFun α) (Metric.ball 0 R) := by
      unfold rQuotFun
      have hnum : DifferentiableOn ℂ (fun z => ∑ m ∈ Finset.range 8, qStarCoeff α (m + 1) * z ^ m)
          (Metric.ball 0 R) := by
        refine DifferentiableOn.fun_sum fun m _ => ?_
        have he : (fun z => qStarCoeff α (m + 1) * z ^ m) =
            (fun _ => qStarCoeff α (m + 1)) * (id ^ m) := rfl
        rw [he]; exact (differentiableOn_const _).mul (differentiableOn_id.pow m)
      exact hnum.div (differentiable_qFun α).differentiableOn hqR
    have hH_cb : ContinuousOn (fun z => (rQuotFun α z) ^ k * qFun α z) (Metric.closedBall 0 (1 / 2)) :=
      ((hrQ_diff.pow k).mul (differentiable_qFun α).differentiableOn).continuousOn.mono
        (Metric.closedBall_subset_ball (by linarith))
    obtain ⟨z_max, _, hz_max⟩ :=
      (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_isMaxOn
        ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ (continuous_norm.comp_continuousOn hH_cb)
    let MH : ℝ := max 0 ‖(rQuotFun α z_max) ^ k * qFun α z_max‖
    have htc0 : taylorCoeff (fun z => (rFun α z) ^ k * qFun α z) j = 0 := by
      refine taylorCoeff_eq_zero_of_norm_le_pow (by linarith : (0 : ℝ) < R)
        ((hr_diff.pow k).mul (differentiable_qFun α).differentiableOn)
        (C := MH) (δ := 1 / 4) (le_max_left 0 _) (by norm_num) (by linarith) ?_ (lt_of_lt_of_le hj_lt hk)
      intro z hz
      have hz_half : z ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hMH_le : ‖(rQuotFun α z) ^ k * qFun α z‖ ≤ MH :=
        le_trans (hz_max hz_half) (le_max_right 0 _)
      change ‖(rFun α z) ^ k * qFun α z‖ ≤ MH * ‖z‖ ^ k
      rw [rFun_eq_mul_rQuotFun, mul_pow, mul_assoc, norm_mul, norm_pow, mul_comm (‖z‖ ^ k)]
      exact mul_le_mul_of_nonneg_right hMH_le (pow_nonneg (norm_nonneg z) k)
    rw [htc0, mul_zero]
  have hsNorm_rk : ∀ m : ℕ, sNorm8 (fun z => (rFun α z) ^ (m + 1) * qFun α z) ≤ gamma8 α := by
    intro m
    induction m with
    | zero =>
      have heq_ball : Set.EqOn (fun z => (rFun α z) ^ 1 * qFun α z) (qStarFun α) (Metric.ball 0 1) := by
        intro z hz
        dsimp only; rw [pow_one]; unfold rFun
        exact div_mul_cancel₀ _ (hqR z (Metric.ball_subset_ball hR.le hz))
      have hs_eq : sNorm8 (fun z => (rFun α z) ^ 1 * qFun α z) = sNorm8 (qStarFun α) := by
        unfold sNorm8
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [taylorCoeff_eq_of_eqOn_ball heq_ball j]
      rw [hs_eq, hsNorm_qStar]
    | succ m ih =>
      have hg_diff : DifferentiableOn ℂ (fun z => (rFun α z) ^ (m + 1) * qFun α z) (Metric.ball 0 R) :=
        (hr_diff.pow (m + 1)).mul (differentiable_qFun α).differentiableOn
      have hg0 : (rFun α 0) ^ (m + 1) * qFun α 0 = 0 := by
        rw [rFun_zero, zero_pow (by omega), zero_mul]
      have hstep := sNorm8_mul_contraction hR hr_diff hr_circle hg_diff hg0
      have hfun_eq :
          (fun z => rFun α z * ((rFun α z) ^ (m + 1) * qFun α z)) =
            fun z => (rFun α z) ^ (m + 2) * qFun α z := by
        funext z; rw [pow_succ']; ring
      rw [hfun_eq] at hstep
      exact hstep.trans ih
  have hMk_abs : ∀ m : ℕ, |(mMoment8 α (m + 1)).re| ≤ gamma8 α := by
    intro m
    rw [mMoment8_eq_sum_taylorCoeff α hinj hα hbn (m + 1)]
    let g : ℂ → ℂ := fun z => (rFun α z) ^ (m + 1) * qFun α z
    have hg0 : taylorCoeff g 0 = 0 := by
      dsimp [g]; rw [taylorCoeff_zero, rFun_zero, zero_pow (by omega), zero_mul]
    have hsum_split :
        (∑ j ∈ Finset.range 8, starRingEnd ℂ (qCoeff α j) * taylorCoeff g j) =
          ∑ j ∈ Finset.Icc (1 : ℕ) 7, starRingEnd ℂ (qCoeff α j) * taylorCoeff g j := by
      have hr8 : (Finset.range 8 : Finset ℕ) = insert 0 (Finset.Icc (1 : ℕ) 7) := by decide
      rw [hr8, Finset.sum_insert (by decide), hg0, mul_zero, zero_add]
    rw [hsum_split]
    have habs_le :
        |(∑ j ∈ Finset.Icc (1 : ℕ) 7, starRingEnd ℂ (qCoeff α j) * taylorCoeff g j).re| ≤
          ∑ j ∈ Finset.Icc (1 : ℕ) 7,
            ((1 / 2 : ℝ) * (((8 - (j : ℝ)) / (j : ℝ)) * ‖taylorCoeff g j‖ ^ 2 +
              ((j : ℝ) / (8 - (j : ℝ))) * ‖qCoeff α j‖ ^ 2)) := by
      calc
        |(∑ j ∈ Finset.Icc (1 : ℕ) 7, starRingEnd ℂ (qCoeff α j) * taylorCoeff g j).re|
            ≤ ‖∑ j ∈ Finset.Icc (1 : ℕ) 7, starRingEnd ℂ (qCoeff α j) * taylorCoeff g j‖ :=
              Complex.abs_re_le_norm _
        _ ≤ ∑ j ∈ Finset.Icc (1 : ℕ) 7, ‖starRingEnd ℂ (qCoeff α j) * taylorCoeff g j‖ :=
              norm_sum_le _ _
        _ ≤ _ := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [norm_mul, RCLike.norm_conj]
              have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
              have hj7 : j ≤ 7 := (Finset.mem_Icc.mp hj).2
              have hw_pos : (0 : ℝ) < (8 - (j : ℝ)) / (j : ℝ) := by
                have h1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
                have h2 : (j : ℝ) ≤ 7 := by exact_mod_cast hj7
                exact div_pos (by linarith) (by linarith)
              let w : ℝ := (8 - (j : ℝ)) / (j : ℝ)
              have hw_inv : ((j : ℝ) / (8 - (j : ℝ))) * ‖qCoeff α j‖ ^ 2 = ‖qCoeff α j‖ ^ 2 / w := by
                dsimp [w]; field_simp [hw_pos.ne']
              rw [hw_inv]
              change ‖qCoeff α j‖ * ‖taylorCoeff g j‖ ≤
                (1 / 2 : ℝ) * (w * ‖taylorCoeff g j‖ ^ 2 + ‖qCoeff α j‖ ^ 2 / w)
              have hsq : 0 ≤ (w * ‖taylorCoeff g j‖ - ‖qCoeff α j‖) ^ 2 / (2 * w) :=
                div_nonneg (sq_nonneg _) (by positivity)
              have hdiff :
                  (1 / 2 : ℝ) * (w * ‖taylorCoeff g j‖ ^ 2 + ‖qCoeff α j‖ ^ 2 / w) -
                    ‖qCoeff α j‖ * ‖taylorCoeff g j‖ =
                    (w * ‖taylorCoeff g j‖ - ‖qCoeff α j‖) ^ 2 / (2 * w) := by
                have hne : 2 * w ≠ 0 := mul_ne_zero two_ne_zero hw_pos.ne'
                rw [eq_div_iff hne]
                have hcancel : (‖qCoeff α j‖ ^ 2 / w) * w = ‖qCoeff α j‖ ^ 2 :=
                  div_mul_cancel₀ _ hw_pos.ne'
                calc
                  ((1 / 2 : ℝ) * (w * ‖taylorCoeff g j‖ ^ 2 + ‖qCoeff α j‖ ^ 2 / w) -
                      ‖qCoeff α j‖ * ‖taylorCoeff g j‖) * (2 * w)
                      = w ^ 2 * ‖taylorCoeff g j‖ ^ 2 + (‖qCoeff α j‖ ^ 2 / w) * w -
                          2 * w * ‖qCoeff α j‖ * ‖taylorCoeff g j‖ := by ring
                  _ = (w * ‖taylorCoeff g j‖ - ‖qCoeff α j‖) ^ 2 := by rw [hcancel]; ring
              linarith
    have hrhs_eq :
        (∑ j ∈ Finset.Icc (1 : ℕ) 7,
          ((1 / 2 : ℝ) * (((8 - (j : ℝ)) / (j : ℝ)) * ‖taylorCoeff g j‖ ^ 2 +
            ((j : ℝ) / (8 - (j : ℝ))) * ‖qCoeff α j‖ ^ 2))) =
          (1 / 2 : ℝ) * (sNorm8 g + gamma8 α) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hdual_q]
      rfl
    rw [hrhs_eq] at habs_le
    have hsg : sNorm8 g ≤ gamma8 α := hsNorm_rk m
    linarith
  have hA_decomp : 2 * (mMoment8 α 0).re + 2 * gamma8 α = A := by
    rw [hM0]
    dsimp [A]
    unfold gamma8 qCoeff
    have hb0 : ‖bCoeff α 0‖ = 1 := by rw [bCoeff_zero]; norm_num
    have hb8 : ‖bCoeff α 8‖ = 1 := by rw [hbn]; norm_num
    have hsym : ∀ j : ℕ, j ≤ 8 → ‖bCoeff α (8 - j)‖ = ‖bCoeff α j‖ := by
      intro j hj
      rw [bCoeff_self_inversive α hα hbn hj, RCLike.norm_conj]
    have hs1 := hsym 1 (by decide)
    have hs2 := hsym 2 (by decide)
    have hs3 := hsym 3 (by decide)
    have hIcc : (Finset.Icc (1 : ℕ) 7) = (Finset.range 7).map ⟨(· + 1), add_left_injective 1⟩ := by decide
    rw [hIcc, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, norm_mul, Complex.norm_real, mul_pow]
    norm_num at hs1 hs2 hs3 ⊢
    rw [hs1, hs2, hs3, hb0, hb8]
    ring
  have hsum_rew :
      (∑ m ∈ Finset.Icc (1 : ℕ) 8,
        ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * 2 *
          ((1 / (2 * Real.pi : ℂ)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * (rFun α (circlePt 1 θ)) ^ m).re) =
        A + gamma8 α +
          (2 / 3 : ℝ) * (mMoment8 α 2).re -
          (1 / 6 : ℝ) * (mMoment8 α 3).re +
          (1 / 15 : ℝ) * (mMoment8 α 4).re -
          (1 / 30 : ℝ) * (mMoment8 α 5).re +
          (2 / 105 : ℝ) * (mMoment8 α 6).re -
          (1 / 84 : ℝ) * (mMoment8 α 7).re := by
    have hre_m : ∀ m ∈ (Finset.Icc (1 : ℕ) 8),
        ((1 / (2 * Real.pi : ℂ)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * (rFun α (circlePt 1 θ)) ^ m).re =
          (mMoment8 α (m - 1)).re + 2 * (mMoment8 α m).re + (mMoment8 α (m + 1)).re := by
      intro m hm
      rw [hterm_eq m (Finset.mem_Icc.mp hm).1]
      simp [Complex.add_re]
    have hcongr :
        (∑ m ∈ Finset.Icc (1 : ℕ) 8,
          ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * 2 *
            ((1 / (2 * Real.pi : ℂ)) *
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                ((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * (rFun α (circlePt 1 θ)) ^ m).re) =
        ∑ m ∈ Finset.Icc (1 : ℕ) 8,
          ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * 2 *
            ((mMoment8 α (m - 1)).re + 2 * (mMoment8 α m).re + (mMoment8 α (m + 1)).re) :=
      Finset.sum_congr rfl fun m hm => by rw [hre_m m hm]
    rw [hcongr]
    have hIcc8 : (Finset.Icc (1 : ℕ) 8) = (Finset.range 8).map ⟨(· + 1), add_left_injective 1⟩ := by decide
    rw [hIcc8, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [hM1, hM_ge8 8 (by decide), hM_ge8 9 (by decide)]
    linarith [hA_decomp]
  rw [hsum_rew]
  have h2 := abs_le.mp (hMk_abs 1)
  have h3 := abs_le.mp (hMk_abs 2)
  have h4 := abs_le.mp (hMk_abs 3)
  have h5 := abs_le.mp (hMk_abs 4)
  have h6 := abs_le.mp (hMk_abs 5)
  have h7 := abs_le.mp (hMk_abs 6)
  have hgamma_nn : 0 ≤ gamma8 α := by
    unfold gamma8
    refine Finset.sum_nonneg fun j hj => ?_
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hj7 : (j : ℝ) ≤ 7 := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    exact mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)) (sq_nonneg _)
  change A ≤ _
  linarith

/-! ## Smooth radial regularization and the eight-atom `2 / e` entropy bound -/

private lemma integral_one_le_of_lt_one
    {F : ℝ → ℝ → ℝ} {M : ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)))
    (hbound : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), F ρ θ) ≤ M) :
    (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), F 1 θ) ≤ M := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  by_contra hgt
  let ε : ℝ := ((1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), F 1 θ) - M) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have huc := hK.uniformContinuousOn_of_continuous hF
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  let ρ : ℝ := max (1 / 2) (1 - δ / 2)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hρ_lt1 : ρ < 1 := max_lt (by norm_num) (by linarith)
  have hρ_mem : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ_pos.le, hρ_lt1.le⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hF1_int : IntervalIntegrable (fun θ : ℝ => F 1 θ) MeasureTheory.volume 0 (2 * Real.pi) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le h2pi.le]
    exact hF.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ => ⟨h1_mem, hθ⟩)
  have hFρ_int : IntervalIntegrable (fun θ : ℝ => F ρ θ) MeasureTheory.volume 0 (2 * Real.pi) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le h2pi.le]
    exact hF.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ => ⟨hρ_mem, hθ⟩)
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), F 1 θ - ε ≤ F ρ θ := by
    intro θ hθ
    have hd : dist ((ρ, θ) : ℝ × ℝ) (1, θ) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      have hsub : 1 - δ / 2 ≤ ρ := le_max_right _ _
      rw [abs_of_neg (by linarith)]
      linarith
    have hdist := hδ (ρ, θ) ⟨hρ_mem, hθ⟩ (1, θ) ⟨h1_mem, hθ⟩ hd
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).1]
  have hint_le :=
    intervalIntegral.integral_mono_on h2pi.le (hF1_int.sub intervalIntegrable_const) hFρ_int hpt
  rw [intervalIntegral.integral_sub hF1_int intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
  have hrew :
      (1 / (2 * Real.pi)) * ((∫ θ in (0 : ℝ)..(2 * Real.pi), F 1 θ) - 2 * Real.pi * ε) =
        (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), F 1 θ) - ε := by
    field_simp [h2pi.ne']
  rw [hrew] at hmul
  have hb := hbound ρ hρ_pos hρ_lt1
  dsimp [ε] at hmul
  linarith

private lemma cayley_re_nonneg_of_norm_lt_one {u : ℂ} (hu : ‖u‖ < 1) :
    0 ≤ ((1 + u) / (1 - u)).re := by
  have hden_ne : 1 - u ≠ 0 := one_sub_ne_zero_of_mem_ball (by
    rw [Metric.mem_ball, dist_zero_right]; exact hu)
  have hconj_ne : starRingEnd ℂ (1 - u) ≠ 0 := by rwa [ne_eq, map_eq_zero]
  have hmul : (1 - u) * starRingEnd ℂ (1 - u) = ((‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (1 - u)
  have hdiv : (1 + u) / (1 - u) = ((1 + u) * starRingEnd ℂ (1 - u)) / ((‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hmul, mul_div_mul_right _ _ hconj_ne]
  rw [hdiv, Complex.div_ofReal_re]
  have hnum : ((1 + u) * starRingEnd ℂ (1 - u)).re = 1 - ‖u‖ ^ 2 := by
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hnum]
  have hnum_nn : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  exact div_nonneg hnum_nn (sq_nonneg _)

private noncomputable def herglotzEight (α : Fin 8 → ℂ) (lam : Fin 8 → ℝ) (z : ℂ) : ℂ :=
  ∑ j : Fin 8, (lam j : ℂ) * ((1 + α j * z) / (1 - α j * z))

private noncomputable def logBEight (α : Fin 8 → ℂ) (z : ℂ) : ℂ :=
  ∑ j : Fin 8, Complex.log (1 - α j * z)

private noncomputable def deltaEight (α : Fin 8 → ℂ) (lam : Fin 8 → ℝ) (z : ℂ) : ℂ :=
  (((∑ j : Fin 8, lam j : ℝ) : ℂ) - herglotzEight α lam z) - 2 * logBEight α z

private lemma hasDerivAt_herglotzEight
    (α : Fin 8 → ℂ) (hα : ∀ j : Fin 8, ‖α j‖ = 1) (lam : Fin 8 → ℝ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (herglotzEight α lam)
      (∑ j : Fin 8, (lam j : ℂ) * ((2 * α j) / (1 - α j * z) ^ 2)) z := by
  have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hfun : herglotzEight α lam = ∑ j ∈ (Finset.univ : Finset (Fin 8)),
      fun w : ℂ => (lam j : ℂ) * ((1 + α j * w) / (1 - α j * w)) := by
    funext w; simp [herglotzEight]
  rw [hfun]
  refine HasDerivAt.sum fun j _ => ?_
  have hden_ne : 1 - α j * z ≠ 0 := one_sub_ne_zero_of_mem_ball (by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, hα j, one_mul]; exact hz_lt)
  have hnum_d : HasDerivAt (fun w : ℂ => 1 + α j * w) (α j) z :=
    ((hasDerivAt_const z (1 : ℂ)).add ((hasDerivAt_id z).const_mul (α j))).congr_deriv (by ring)
  have hden_d : HasDerivAt (fun w : ℂ => 1 - α j * w) (-α j) z :=
    ((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).const_mul (α j))).congr_deriv (by ring)
  exact ((hnum_d.div hden_d hden_ne).const_mul (lam j : ℂ)).congr_deriv (by ring)

private lemma hasDerivAt_logBEight
    (α : Fin 8 → ℂ) (hα : ∀ j : Fin 8, ‖α j‖ = 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (logBEight α) (∑ j : Fin 8, (-α j) / (1 - α j * z)) z := by
  have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hfun : logBEight α = ∑ j ∈ (Finset.univ : Finset (Fin 8)),
      fun w : ℂ => Complex.log (1 - α j * w) := by
    funext w; simp [logBEight]
  rw [hfun]
  refine HasDerivAt.sum fun j _ => ?_
  have hu_lt : ‖α j * z‖ < 1 := by rw [norm_mul, hα j, one_mul]; exact hz_lt
  have hre_pos : 0 < (1 - α j * z).re := by
    have := (abs_le.mp (Complex.abs_re_le_norm (α j * z))).2
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have hslit : 1 - α j * z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos)
  have hlin : HasDerivAt (fun w : ℂ => 1 - α j * w) (-α j) z :=
    ((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).const_mul (α j))).congr_deriv (by ring)
  exact ((Complex.hasDerivAt_log hslit).comp z hlin).congr_deriv (by rw [mul_comm, ← div_eq_mul_inv])

private lemma exp_logBEight
    (α : Fin 8 → ℂ) (hα : ∀ j : Fin 8, ‖α j‖ = 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.exp (logBEight α z) = bFun α z := by
  have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  unfold logBEight bFun
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hne : 1 - α j * z ≠ 0 := one_sub_ne_zero_of_mem_ball (by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, hα j, one_mul]; exact hz_lt)
  exact Complex.exp_log hne

private lemma deltaEight_taylorCoeff_eq_zero
    (α : Fin 8 → ℂ) (hα : ∀ j : Fin 8, ‖α j‖ = 1) (lam : Fin 8 → ℝ)
    (hmatch : ∀ k ≤ 8,
      taylorCoeff (fun z => Complex.exp (-herglotzEight α lam z)) k =
        taylorCoeff (fun z => ((Real.exp (-(∑ j : Fin 8, lam j)) : ℝ) : ℂ) * (bFun α z) ^ 2) k) :
    ∀ k ≤ 8, taylorCoeff (deltaEight α lam) k = 0 := by
  let t : ℝ := ∑ j : Fin 8, lam j
  let f : ℂ → ℂ := fun z => Complex.exp (-herglotzEight α lam z)
  let E : ℂ → ℂ := fun z => ((Real.exp (-t) : ℝ) : ℂ) * (bFun α z) ^ 2
  have hH_diff : DifferentiableOn ℂ (herglotzEight α lam) (Metric.ball 0 1) :=
    fun z hz => (hasDerivAt_herglotzEight α hα lam hz).differentiableAt.differentiableWithinAt
  have hLB_diff : DifferentiableOn ℂ (logBEight α) (Metric.ball 0 1) :=
    fun z hz => (hasDerivAt_logBEight α hα hz).differentiableAt.differentiableWithinAt
  have hE_eq_exp : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      E z = Complex.exp (-(t : ℂ) + 2 * logBEight α z) := by
    intro z hz
    dsimp [E]
    rw [Complex.exp_add, ← Complex.ofReal_neg, Complex.ofReal_exp,
      show (2 : ℂ) * logBEight α z = logBEight α z + logBEight α z by ring,
      Complex.exp_add, exp_logBEight α hα hz, sq]
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := hH_diff.neg.cexp
  have hE_diff : DifferentiableOn ℂ E (Metric.ball 0 1) :=
    (differentiableOn_const _).mul (((differentiable_bFun α).pow 2).differentiableOn)
  have hΔ_diff : DifferentiableOn ℂ (deltaEight α lam) (Metric.ball 0 1) :=
    ((differentiableOn_const _).sub hH_diff).sub (hLB_diff.const_mul 2)
  have hderiv_rel : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (deltaEight α lam) z =
        ((deriv f z - deriv E z) + deriv (herglotzEight α lam) z * (f z - E z)) / E z := by
    intro z hz
    have hdH := hasDerivAt_herglotzEight α hα lam hz
    have hdLB := hasDerivAt_logBEight α hα hz
    have hdf : HasDerivAt f (-deriv (herglotzEight α lam) z * f z) z := by
      have h1 : HasDerivAt f (Complex.exp (-herglotzEight α lam z) *
          -(∑ j : Fin 8, (lam j : ℂ) * ((2 * α j) / (1 - α j * z) ^ 2))) z :=
        (hdH.neg).cexp
      refine h1.congr_deriv ?_
      rw [hdH.deriv]
      dsimp [f]
      ring
    have hdE_exp : HasDerivAt (fun w => Complex.exp (-(t : ℂ) + 2 * logBEight α w))
        ((2 * deriv (logBEight α) z) * E z) z := by
      have h1 : HasDerivAt (fun w => Complex.exp (-(t : ℂ) + 2 * logBEight α w))
          (Complex.exp (-(t : ℂ) + 2 * logBEight α z) *
            (0 + 2 * (∑ j : Fin 8, (-α j) / (1 - α j * z)))) z :=
        ((hasDerivAt_const z (-(t : ℂ))).add (hdLB.const_mul 2)).cexp
      refine h1.congr_deriv ?_
      rw [← hE_eq_exp z hz, hdLB.deriv]
      ring
    have hdE : HasDerivAt E ((2 * deriv (logBEight α) z) * E z) z :=
      hdE_exp.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) hE_eq_exp)
    have hdΔ : HasDerivAt (deltaEight α lam)
        (-deriv (herglotzEight α lam) z - 2 * deriv (logBEight α) z) z := by
      have h1 : HasDerivAt (deltaEight α lam)
          ((0 - ∑ j : Fin 8, (lam j : ℂ) * ((2 * α j) / (1 - α j * z) ^ 2)) -
            2 * (∑ j : Fin 8, (-α j) / (1 - α j * z))) z :=
        ((hasDerivAt_const z (t : ℂ)).sub hdH).sub (hdLB.const_mul 2)
      refine h1.congr_deriv ?_
      rw [hdH.deriv, hdLB.deriv]
      ring
    have hE_ne : E z ≠ 0 := by rw [hE_eq_exp z hz]; exact Complex.exp_ne_zero _
    rw [hdΔ.deriv, hdf.deriv, hdE.deriv, eq_div_iff hE_ne]
    ring
  have hfE_tc : ∀ k ≤ 8, taylorCoeff (fun z => f z - E z) k = 0 := by
    intro k hk
    rw [taylorCoeff_sub_of_ball zero_lt_one hf_diff hE_diff k, hmatch k hk, sub_self]
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    taylor_truncation_remainder_ball (show DifferentiableOn ℂ (fun z => f z - E z) (Metric.ball 0 1)
      from hf_diff.sub hE_diff) 8
  have hdfE_diff : DifferentiableOn ℂ (fun z => deriv f z - deriv E z) (Metric.ball 0 1) :=
    (hf_diff.deriv Metric.isOpen_ball).sub (hE_diff.deriv Metric.isOpen_ball)
  have hdfE_tc : ∀ j ≤ 7, taylorCoeff (fun z => deriv f z - deriv E z) j = 0 := by
    intro j hj
    rw [taylorCoeff_sub_of_ball zero_lt_one
      (hf_diff.deriv Metric.isOpen_ball) (hE_diff.deriv Metric.isOpen_ball) j,
      taylorCoeff_deriv f j, taylorCoeff_deriv E j, hmatch (j + 1) (by omega), sub_self]
  obtain ⟨C₂, hC₂0, hC₂⟩ := taylor_truncation_remainder_ball hdfE_diff 7
  have hdH_cb : ContinuousOn (deriv (herglotzEight α lam)) (Metric.closedBall 0 (1 / 2)) :=
    (hH_diff.deriv Metric.isOpen_ball).continuousOn.mono (Metric.closedBall_subset_ball (by norm_num))
  obtain ⟨zH, _, hzH⟩ :=
    (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ (continuous_norm.comp_continuousOn hdH_cb)
  let MH : ℝ := max 0 ‖deriv (herglotzEight α lam) zH‖
  have hEinv_cb : ContinuousOn (fun z => (E z)⁻¹) (Metric.closedBall 0 (1 / 2)) := by
    refine ContinuousOn.inv₀ (hE_diff.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num))) ?_
    intro z hz
    rw [hE_eq_exp z (Metric.closedBall_subset_ball (by norm_num) hz)]
    exact Complex.exp_ne_zero _
  obtain ⟨zE, _, hzE⟩ :=
    (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ (continuous_norm.comp_continuousOn hEinv_cb)
  let ME : ℝ := max 0 ‖(E zE)⁻¹‖
  have hdΔ_tc : ∀ j < 8, taylorCoeff (deriv (deltaEight α lam)) j = 0 := by
    intro j hj
    refine taylorCoeff_eq_zero_of_norm_le_pow zero_lt_one (hΔ_diff.deriv Metric.isOpen_ball)
      (m := 8) (C := (C₂ + MH * C₁) * ME) (δ := 1 / 4) (by positivity) (by norm_num) (by norm_num) ?_ hj
    intro z hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hz_half : z ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have h1 : ‖f z - E z‖ ≤ C₁ * ‖z‖ ^ 9 := by
      have h := hC₁ z hz
      have hsum0 : (∑ k ∈ Finset.range 9, taylorCoeff (fun w => f w - E w) k * z ^ k) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hfE_tc k (by have := Finset.mem_range.mp hk; omega), zero_mul]
      simpa [hsum0] using h
    have h2 : ‖deriv f z - deriv E z‖ ≤ C₂ * ‖z‖ ^ 8 := by
      have h := hC₂ z hz
      have hsum0 : (∑ k ∈ Finset.range 8, taylorCoeff (fun w => deriv f w - deriv E w) k * z ^ k) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hdfE_tc k (by have := Finset.mem_range.mp hk; omega), zero_mul]
      simpa [hsum0] using h
    have hH_le : ‖deriv (herglotzEight α lam) z‖ ≤ MH := le_trans (hzH hz_half) (le_max_right 0 _)
    have hE_le : ‖(E z)⁻¹‖ ≤ ME := le_trans (hzE hz_half) (le_max_right 0 _)
    have hz1 : ‖z‖ ≤ 1 := by linarith
    have hz9_le : ‖z‖ ^ 9 ≤ ‖z‖ ^ 8 := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg z) 8) hz1
    rw [hderiv_rel z hz_ball, div_eq_mul_inv, norm_mul]
    have hnum_le :
        ‖(deriv f z - deriv E z) + deriv (herglotzEight α lam) z * (f z - E z)‖ ≤
          (C₂ + MH * C₁) * ‖z‖ ^ 8 := by
      have hMC1 : 0 ≤ MH * C₁ := mul_nonneg (le_max_left 0 _) hC₁0
      calc
        ‖(deriv f z - deriv E z) + deriv (herglotzEight α lam) z * (f z - E z)‖
            ≤ ‖deriv f z - deriv E z‖ + ‖deriv (herglotzEight α lam) z‖ * ‖f z - E z‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul])
        _ ≤ C₂ * ‖z‖ ^ 8 + MH * (C₁ * ‖z‖ ^ 9) :=
              add_le_add h2 (mul_le_mul hH_le h1 (norm_nonneg _) (le_max_left 0 _))
        _ = C₂ * ‖z‖ ^ 8 + (MH * C₁) * ‖z‖ ^ 9 := by ring
        _ ≤ C₂ * ‖z‖ ^ 8 + (MH * C₁) * ‖z‖ ^ 8 :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hz9_le hMC1)
        _ = (C₂ + MH * C₁) * ‖z‖ ^ 8 := by ring
    calc
      ‖(deriv f z - deriv E z) + deriv (herglotzEight α lam) z * (f z - E z)‖ * ‖(E z)⁻¹‖
          ≤ ((C₂ + MH * C₁) * ‖z‖ ^ 8) * ME :=
            mul_le_mul hnum_le hE_le (norm_nonneg _) (by positivity)
      _ = ((C₂ + MH * C₁) * ME) * ‖z‖ ^ 8 := by ring
  intro k hk
  rcases k with _ | m
  · rw [taylorCoeff_zero]
    unfold deltaEight herglotzEight logBEight
    simp [Complex.ofReal_sum]
  · have hm : m < 8 := by omega
    have htc := taylorCoeff_deriv (deltaEight α lam) m
    rw [hdΔ_tc m hm] at htc
    have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp htc.symm).resolve_left hm1_ne

private noncomputable def entropyRegIntegrand (α : Fin 8 → ℂ) (ρ θ : ℝ) : ℝ :=
  ‖bFun α (circlePt 1 θ)‖ ^ 2 * Real.log (‖qFun α ((ρ : ℂ) * circlePt 1 θ)‖ ^ 2) +
    ∑ m ∈ Finset.Icc (1 : ℕ) 8,
      ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * 2 *
        (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * (rFun α ((ρ : ℂ) * circlePt 1 θ)) ^ m).re

private noncomputable def logRTruncEight (α : Fin 8 → ℂ) (ρ : ℝ) (z : ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc (1 : ℕ) 8, ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) * (rFun α ((ρ : ℂ) * z)) ^ m

private lemma radial_pairings_lt_one
    (α : Fin 8 → ℂ) (hinj : Function.Injective α)
    (hα : ∀ j : Fin 8, ‖α j‖ = 1) (hbn : bCoeff α 8 = 1)
    (lam : Fin 8 → ℝ)
    (hΔ_tc : ∀ k ≤ 8, taylorCoeff (deltaEight α lam) k = 0)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt1 : ρ < 1) :
    ((1 / (2 * Real.pi)) *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) *
          deltaEight α lam ((ρ : ℂ) * circlePt 1 θ)).re) = 0) ∧
    ((1 / (2 * Real.pi)) *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        2 * (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) *
          Complex.log (1 + rFun α ((ρ : ℂ) * circlePt 1 θ))).re) =
     (1 / (2 * Real.pi)) *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        2 * (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) *
          logRTruncEight α ρ (circlePt 1 θ)).re)) := by
  have h1ρ : 1 < 1 / ρ := (one_lt_div hρ_pos).mpr hρ_lt1
  obtain ⟨R, hR, hqR⟩ := exists_radius_gt_one_qFun_ne_zero (by decide) α hinj hα hbn
  have hr_diff : DifferentiableOn ℂ (rFun α) (Metric.ball 0 R) :=
    (differentiable_qStarFun α).differentiableOn.div (differentiable_qFun α).differentiableOn hqR
  have hH_diff : DifferentiableOn ℂ (herglotzEight α lam) (Metric.ball 0 1) :=
    fun z hz => (hasDerivAt_herglotzEight α hα lam hz).differentiableAt.differentiableWithinAt
  have hLB_diff : DifferentiableOn ℂ (logBEight α) (Metric.ball 0 1) :=
    fun z hz => (hasDerivAt_logBEight α hα hz).differentiableAt.differentiableWithinAt
  have hΔ_diff : DifferentiableOn ℂ (deltaEight α lam) (Metric.ball 0 1) :=
    ((differentiableOn_const _).sub hH_diff).sub (hLB_diff.const_mul 2)
  obtain ⟨C_Δ, hC_Δ0, hC_Δ⟩ := taylor_truncation_remainder_ball hΔ_diff 8
  obtain ⟨C_L, hC_L0, hC_L⟩ := taylor_truncation_remainder_ball differentiableOn_log_one_add 8
  have hB2_cb : ContinuousOn (fun z => (bFun α z) ^ 2) (Metric.closedBall 0 (1 / 2)) :=
    (((differentiable_bFun α).pow 2).continuous).continuousOn
  obtain ⟨zB, _, hzB⟩ :=
    (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ (continuous_norm.comp_continuousOn hB2_cb)
  let MB : ℝ := max 0 ‖(bFun α zB) ^ 2‖
  have hΔρ_diff : DifferentiableOn ℂ (fun z => deltaEight α lam ((ρ : ℂ) * z)) (Metric.ball 0 (1 / ρ)) := by
    refine hΔ_diff.comp ((differentiable_const (ρ : ℂ)).mul differentiable_id).differentiableOn ?_
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    exact (lt_div_iff₀' hρ_pos).mp hz
  have hBΔ_tc0 : taylorCoeff (fun z => (bFun α z) ^ 2 * deltaEight α lam ((ρ : ℂ) * z)) 8 = 0 := by
    refine taylorCoeff_eq_zero_of_norm_le_pow (by linarith)
      ((((differentiable_bFun α).pow 2).differentiableOn).mul hΔρ_diff)
      (m := 9) (C := MB * C_Δ) (δ := 1 / 4) (by positivity) (by norm_num) (by linarith) ?_ (by decide)
    intro z hz
    have hz_half : z ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hρz_lt : ‖(ρ : ℂ) * z‖ ≤ 1 / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      nlinarith [norm_nonneg z]
    have hΔ_le : ‖deltaEight α lam ((ρ : ℂ) * z)‖ ≤ C_Δ * ‖z‖ ^ 9 := by
      have h := hC_Δ ((ρ : ℂ) * z) hρz_lt
      have hsum0 : (∑ k ∈ Finset.range 9, taylorCoeff (deltaEight α lam) k * ((ρ : ℂ) * z) ^ k) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hΔ_tc k (by have := Finset.mem_range.mp hk; omega), zero_mul]
      rw [hsum0, sub_zero] at h
      have hpow_le : ‖(ρ : ℂ) * z‖ ^ 9 ≤ ‖z‖ ^ 9 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 9
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
        exact mul_le_of_le_one_left (norm_nonneg z) hρ_lt1.le
      exact h.trans (mul_le_mul_of_nonneg_left hpow_le hC_Δ0)
    change ‖(bFun α z) ^ 2 * deltaEight α lam ((ρ : ℂ) * z)‖ ≤ (MB * C_Δ) * ‖z‖ ^ 9
    rw [norm_mul]
    calc
      ‖(bFun α z) ^ 2‖ * ‖deltaEight α lam ((ρ : ℂ) * z)‖
          ≤ MB * (C_Δ * ‖z‖ ^ 9) :=
            mul_le_mul (le_trans (hzB hz_half) (le_max_right 0 _)) hΔ_le (norm_nonneg _) (le_max_left 0 _)
      _ = (MB * C_Δ) * ‖z‖ ^ 9 := by ring
  have hΔ_pair := bFun_norm_sq_integral_eq_taylorCoeff α hα hbn h1ρ hΔρ_diff
  rw [hBΔ_tc0] at hΔ_pair
  let G : ℂ → ℂ := fun z => Complex.log (1 + rFun α ((ρ : ℂ) * z))
  have hrρ_diff : DifferentiableOn ℂ (fun z => rFun α ((ρ : ℂ) * z)) (Metric.ball 0 (1 / ρ)) := by
    refine hr_diff.comp ((differentiable_const (ρ : ℂ)).mul differentiable_id).differentiableOn ?_
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    exact ((lt_div_iff₀' hρ_pos).mp hz).trans hR
  have hrρ_lt1 : ∀ z ∈ Metric.ball (0 : ℂ) (1 / ρ), ‖rFun α ((ρ : ℂ) * z)‖ < 1 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hρz_lt1 : ‖(ρ : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      exact (lt_div_iff₀' hρ_pos).mp hz
    exact (norm_rFun_le_norm_closedBall (by decide) α hinj hα hbn ((ρ : ℂ) * z)
      (by rw [Metric.mem_closedBall, dist_zero_right]; exact hρz_lt1.le)).trans_lt hρz_lt1
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 (1 / ρ)) :=
    differentiableOn_log_one_add.comp hrρ_diff fun z hz => by
      rw [Metric.mem_ball, dist_zero_right]; exact hrρ_lt1 z hz
  have hGtr_diff : DifferentiableOn ℂ (logRTruncEight α ρ) (Metric.ball 0 (1 / ρ)) := by
    unfold logRTruncEight
    refine DifferentiableOn.fun_sum fun m _ => ?_
    exact (differentiableOn_const _).mul (hrρ_diff.pow m)
  have hBG1_diff : DifferentiableOn ℂ (fun z => (bFun α z) ^ 2 * G z) (Metric.ball 0 (1 / ρ)) :=
    (((differentiable_bFun α).pow 2).differentiableOn).mul hG_diff
  have hBG2_diff : DifferentiableOn ℂ (fun z => (bFun α z) ^ 2 * logRTruncEight α ρ z) (Metric.ball 0 (1 / ρ)) :=
    (((differentiable_bFun α).pow 2).differentiableOn).mul hGtr_diff
  have hBG_tc :
      taylorCoeff (fun z => (bFun α z) ^ 2 * G z) 8 =
        taylorCoeff (fun z => (bFun α z) ^ 2 * logRTruncEight α ρ z) 8 := by
    have hdiff0 : taylorCoeff (fun z => (bFun α z) ^ 2 * G z - (bFun α z) ^ 2 * logRTruncEight α ρ z) 8 = 0 := by
      refine taylorCoeff_eq_zero_of_norm_le_pow (by linarith)
        (show DifferentiableOn ℂ (fun z => (bFun α z) ^ 2 * G z - (bFun α z) ^ 2 * logRTruncEight α ρ z)
          (Metric.ball 0 (1 / ρ)) from hBG1_diff.sub hBG2_diff)
        (m := 9) (C := MB * C_L) (δ := 1 / 4) (by positivity) (by norm_num) (by linarith) ?_ (by decide)
      intro z hz
      have hz_half : z ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      let w : ℂ := rFun α ((ρ : ℂ) * z)
      have hw_le_z : ‖w‖ ≤ ‖z‖ := by
        have hρz_le : ‖(ρ : ℂ) * z‖ ≤ ‖z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
          exact mul_le_of_le_one_left (norm_nonneg z) hρ_lt1.le
        exact (norm_rFun_le_norm_closedBall (by decide) α hinj hα hbn ((ρ : ℂ) * z)
          (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)).trans hρz_le
      have hG_le : ‖G z - logRTruncEight α ρ z‖ ≤ C_L * ‖z‖ ^ 9 := by
        have hw_quarter : ‖w‖ ≤ 1 / 4 := hw_le_z.trans hz
        have h := hC_L w hw_quarter
        have htrunc_eq :
            (∑ k ∈ Finset.range 9, taylorCoeff (fun u => Complex.log (1 + u)) k * w ^ k) =
              logRTruncEight α ρ z := by
          rw [Finset.sum_range_succ', taylorCoeff_log_one_add_zero, zero_mul, add_zero]
          unfold logRTruncEight
          dsimp [w]
          have hIcc8 : (Finset.Icc (1 : ℕ) 8) = (Finset.range 8).map ⟨(· + 1), add_left_injective 1⟩ := by
            decide
          rw [hIcc8, Finset.sum_map]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Function.Embedding.coeFn_mk, taylorCoeff_log_one_add_succ, Nat.add_sub_cancel]
        rw [htrunc_eq] at h
        exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_le_z 9) hC_L0)
      change ‖(bFun α z) ^ 2 * G z - (bFun α z) ^ 2 * logRTruncEight α ρ z‖ ≤ (MB * C_L) * ‖z‖ ^ 9
      rw [← mul_sub, norm_mul]
      calc
        ‖(bFun α z) ^ 2‖ * ‖G z - logRTruncEight α ρ z‖
            ≤ MB * (C_L * ‖z‖ ^ 9) :=
              mul_le_mul (le_trans (hzB hz_half) (le_max_right 0 _)) hG_le (norm_nonneg _) (le_max_left 0 _)
        _ = (MB * C_L) * ‖z‖ ^ 9 := by ring
    have hsub := taylorCoeff_sub_of_ball (by linarith) hBG1_diff hBG2_diff 8
    rw [hdiff0] at hsub
    exact sub_eq_zero.mp hsub.symm
  have hG_pair := bFun_norm_sq_integral_eq_taylorCoeff α hα hbn h1ρ hG_diff
  rw [hBG_tc, ← bFun_norm_sq_integral_eq_taylorCoeff α hα hbn h1ρ hGtr_diff] at hG_pair
  have hb_cont : Continuous (fun θ : ℝ => ‖bFun α (circlePt 1 θ)‖ ^ 2) :=
    (((differentiable_bFun α).continuous.comp (continuous_circlePt 1)).norm).pow 2
  have hΔ_cont : Continuous (fun θ : ℝ => deltaEight α lam ((ρ : ℂ) * circlePt 1 θ)) :=
    hΔρ_diff.continuousOn.comp_continuous (continuous_circlePt 1)
      (fun θ => by rw [Metric.mem_ball, dist_zero_right, norm_circlePt zero_le_one θ]; exact h1ρ)
  have hG_cont : Continuous (fun θ : ℝ => G (circlePt 1 θ)) :=
    hG_diff.continuousOn.comp_continuous (continuous_circlePt 1)
      (fun θ => by rw [Metric.mem_ball, dist_zero_right, norm_circlePt zero_le_one θ]; exact h1ρ)
  have hGtr_cont : Continuous (fun θ : ℝ => logRTruncEight α ρ (circlePt 1 θ)) :=
    hGtr_diff.continuousOn.comp_continuous (continuous_circlePt 1)
      (fun θ => by rw [Metric.mem_ball, dist_zero_right, norm_circlePt zero_le_one θ]; exact h1ρ)
  refine ⟨?_, ?_⟩
  · have hi : IntervalIntegrable
        (fun θ : ℝ => ((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * deltaEight α lam ((ρ : ℂ) * circlePt 1 θ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      ((Complex.continuous_ofReal.comp hb_cont).mul hΔ_cont).intervalIntegrable 0 (2 * Real.pi)
    have hre := intervalIntegral.intervalIntegral_re hi
    simp only [RCLike.re_to_complex] at hre
    rw [hre]
    have hre_mul :
        (1 / (2 * Real.pi)) *
          (∫ x in (0 : ℝ)..(2 * Real.pi),
            ((‖bFun α (circlePt 1 x)‖ ^ 2 : ℝ) : ℂ) * deltaEight α lam ((ρ : ℂ) * circlePt 1 x)).re =
        ((1 / (2 * Real.pi : ℂ)) *
          ∫ x in (0 : ℝ)..(2 * Real.pi),
            ((‖bFun α (circlePt 1 x)‖ ^ 2 : ℝ) : ℂ) * deltaEight α lam ((ρ : ℂ) * circlePt 1 x)).re := by
      have hc : (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre_mul, hΔ_pair, Complex.zero_re]
  · have hiG : IntervalIntegrable
        (fun θ : ℝ => ((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * G (circlePt 1 θ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      ((Complex.continuous_ofReal.comp hb_cont).mul hG_cont).intervalIntegrable 0 (2 * Real.pi)
    have hiGtr : IntervalIntegrable
        (fun θ : ℝ => ((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * logRTruncEight α ρ (circlePt 1 θ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      ((Complex.continuous_ofReal.comp hb_cont).mul hGtr_cont).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hre1 := intervalIntegral.intervalIntegral_re hiG
    have hre2 := intervalIntegral.intervalIntegral_re hiGtr
    simp only [RCLike.re_to_complex] at hre1 hre2
    rw [hre1, hre2]
    have h2pi_c : (1 / (2 * Real.pi : ℂ)) ≠ 0 :=
      one_div_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hint_eq :
        (∫ x in (0 : ℝ)..(2 * Real.pi),
            ((‖bFun α (circlePt 1 x)‖ ^ 2 : ℝ) : ℂ) * G (circlePt 1 x)) =
          ∫ x in (0 : ℝ)..(2 * Real.pi),
            ((‖bFun α (circlePt 1 x)‖ ^ 2 : ℝ) : ℂ) * logRTruncEight α ρ (circlePt 1 x) :=
      mul_left_cancel₀ h2pi_c hG_pair
    rw [hint_eq]

private lemma radial_entropy_bound_lt_one
    (α : Fin 8 → ℂ) (hinj : Function.Injective α)
    (hα : ∀ j : Fin 8, ‖α j‖ = 1) (hbn : bCoeff α 8 = 1)
    (lam : Fin 8 → ℝ) (hlam : ∀ j : Fin 8, 0 ≤ lam j)
    (hΔ_tc : ∀ k ≤ 8, taylorCoeff (deltaEight α lam) k = 0)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt1 : ρ < 1) :
    (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), entropyRegIntegrand α ρ θ) ≤
      (∑ j : Fin 8, lam j) * (∑ k ∈ Finset.range 9, ‖bCoeff α k‖ ^ 2) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1ρ : 1 < 1 / ρ := (one_lt_div hρ_pos).mpr hρ_lt1
  obtain ⟨R, hR, hqR⟩ := exists_radius_gt_one_qFun_ne_zero (by decide) α hinj hα hbn
  have hr_diff : DifferentiableOn ℂ (rFun α) (Metric.ball 0 R) :=
    (differentiable_qStarFun α).differentiableOn.div (differentiable_qFun α).differentiableOn hqR
  have hH_diff : DifferentiableOn ℂ (herglotzEight α lam) (Metric.ball 0 1) :=
    fun z hz => (hasDerivAt_herglotzEight α hα lam hz).differentiableAt.differentiableWithinAt
  have hLB_diff : DifferentiableOn ℂ (logBEight α) (Metric.ball 0 1) :=
    fun z hz => (hasDerivAt_logBEight α hα hz).differentiableAt.differentiableWithinAt
  have hΔ_diff : DifferentiableOn ℂ (deltaEight α lam) (Metric.ball 0 1) :=
    ((differentiableOn_const _).sub hH_diff).sub (hLB_diff.const_mul 2)
  obtain ⟨hΔ_re, hG_re⟩ := radial_pairings_lt_one α hinj hα hbn lam hΔ_tc hρ_pos hρ_lt1
  let G : ℂ → ℂ := fun z => Complex.log (1 + rFun α ((ρ : ℂ) * z))
  have hpt_θ :
      ∀ θ : ℝ,
        entropyRegIntegrand α ρ θ +
            (2 * (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * G (circlePt 1 θ)).re -
              2 * (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * logRTruncEight α ρ (circlePt 1 θ)).re) +
            (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * deltaEight α lam ((ρ : ℂ) * circlePt 1 θ)).re ≤
          (∑ j : Fin 8, lam j) * ‖bFun α (circlePt 1 θ)‖ ^ 2 := by
    intro θ
    let w : ℂ := (ρ : ℂ) * circlePt 1 θ
    have hw_norm : ‖w‖ = ρ := by
      dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
        norm_circlePt zero_le_one θ, mul_one]
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, hw_norm]; exact hρ_lt1
    have hqw_ne : qFun α w ≠ 0 := qFun_ne_zero_closedBall (by decide) α hinj hα hbn w
      (by rw [Metric.mem_closedBall, dist_zero_right, hw_norm]; exact hρ_lt1.le)
    have hrw_lt1 : ‖rFun α w‖ < 1 := by
      calc
        ‖rFun α w‖ ≤ ‖w‖ := norm_rFun_le_norm_closedBall (by decide) α hinj hα hbn w
          (by rw [Metric.mem_closedBall, dist_zero_right, hw_norm]; exact hρ_lt1.le)
        _ = ρ := hw_norm
        _ < 1 := hρ_lt1
    have h1rw_ne : 1 + rFun α w ≠ 0 := fun h0 => by
      have : ‖rFun α w‖ = 1 := by
        have heq : rFun α w = -1 := eq_neg_of_add_eq_zero_right h0
        rw [heq, norm_neg, norm_one]
      linarith
    have hLB_re : 2 * (logBEight α w).re = Real.log (‖bFun α w‖ ^ 2) := by
      have h1 : (logBEight α w).re = Real.log ‖bFun α w‖ := by
        rw [← exp_logBEight α hα hw_ball, Complex.norm_exp]
        exact (Real.log_exp _).symm
      rw [h1, Real.log_pow, Nat.cast_ofNat]
    have hG_re_pt : 2 * (G (circlePt 1 θ)).re = Real.log (‖1 + rFun α w‖ ^ 2) := by
      have h1 : (G (circlePt 1 θ)).re = Real.log ‖1 + rFun α w‖ := Complex.log_re (1 + rFun α w)
      rw [h1, Real.log_pow, Nat.cast_ofNat]
    have hB_log_split :
        Real.log (‖bFun α w‖ ^ 2) =
          Real.log (‖qFun α w‖ ^ 2) + Real.log (‖1 + rFun α w‖ ^ 2) := by
      have hfac : bFun α w = qFun α w * (1 + rFun α w) := by
        rw [bFun_eq_qFun_add_qStarFun (by decide) α w]
        unfold rFun; field_simp [hqw_ne]
      rw [hfac, norm_mul, mul_pow,
        Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr hqw_ne))
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr h1rw_ne))]
    have hH_re_nn : 0 ≤ (herglotzEight α lam w).re := by
      unfold herglotzEight
      rw [Complex.re_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      refine mul_nonneg (hlam j) (cayley_re_nonneg_of_norm_lt_one ?_)
      rw [norm_mul, hα j, one_mul, hw_norm]
      exact hρ_lt1
    have hGtr_sum :
        2 * (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * logRTruncEight α ρ (circlePt 1 θ)).re =
          ∑ m ∈ Finset.Icc (1 : ℕ) 8,
            ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * 2 *
              (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * (rFun α w) ^ m).re := by
      unfold logRTruncEight
      dsimp [w]
      rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hcoeff : ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) = (((-1 : ℝ) ^ (m - 1) / (m : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [← mul_assoc, mul_comm (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ)), mul_assoc,
        hcoeff, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    have hG_mul_re :
        2 * (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * G (circlePt 1 θ)).re =
          ‖bFun α (circlePt 1 θ)‖ ^ 2 * Real.log (‖1 + rFun α w‖ ^ 2) := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← mul_left_comm, hG_re_pt]
    have hΔ_mul_re :
        (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * deltaEight α lam w).re =
          ‖bFun α (circlePt 1 θ)‖ ^ 2 *
            ((∑ j : Fin 8, lam j) - (herglotzEight α lam w).re - Real.log (‖bFun α w‖ ^ 2)) := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      unfold deltaEight
      rw [Complex.sub_re, Complex.sub_re, Complex.ofReal_re,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, hLB_re]
    unfold entropyRegIntegrand
    change ‖bFun α (circlePt 1 θ)‖ ^ 2 * Real.log (‖qFun α w‖ ^ 2) +
        (∑ m ∈ Finset.Icc (1 : ℕ) 8,
          ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * 2 *
            (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * (rFun α w) ^ m).re) +
        (2 * (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * G (circlePt 1 θ)).re -
          2 * (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * logRTruncEight α ρ (circlePt 1 θ)).re) +
        (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * deltaEight α lam w).re ≤
      (∑ j : Fin 8, lam j) * ‖bFun α (circlePt 1 θ)‖ ^ 2
    rw [hGtr_sum, hG_mul_re, hΔ_mul_re, hB_log_split]
    have hprod_nn : 0 ≤ ‖bFun α (circlePt 1 θ)‖ ^ 2 * (herglotzEight α lam w).re :=
      mul_nonneg (sq_nonneg _) hH_re_nn
    linarith
  have hw_cont : Continuous (fun θ : ℝ => (ρ : ℂ) * circlePt 1 θ) :=
    (continuous_const : Continuous (fun _ : ℝ => (ρ : ℂ))).mul (continuous_circlePt 1)
  have hb_cont : Continuous (fun θ : ℝ => ‖bFun α (circlePt 1 θ)‖ ^ 2) :=
    (((differentiable_bFun α).continuous.comp (continuous_circlePt 1)).norm).pow 2
  have hlogq_cont : Continuous (fun θ : ℝ => Real.log (‖qFun α ((ρ : ℂ) * circlePt 1 θ)‖ ^ 2)) := by
    refine Continuous.log ((((differentiable_qFun α).continuous.comp hw_cont).norm).pow 2) ?_
    intro θ
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (qFun_ne_zero_closedBall (by decide) α hinj hα hbn
      ((ρ : ℂ) * circlePt 1 θ) (by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ_pos.le, norm_circlePt zero_le_one θ, mul_one]
        exact hρ_lt1.le)))
  have hr_cont : Continuous (fun θ : ℝ => rFun α ((ρ : ℂ) * circlePt 1 θ)) :=
    hr_diff.continuousOn.comp_continuous hw_cont fun θ => by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ_pos.le, norm_circlePt zero_le_one θ, mul_one]
      exact hρ_lt1.trans hR
  have hΔ_cont : Continuous (fun θ : ℝ => deltaEight α lam ((ρ : ℂ) * circlePt 1 θ)) :=
    hΔ_diff.continuousOn.comp_continuous hw_cont fun θ => by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ_pos.le, norm_circlePt zero_le_one θ, mul_one]
      exact hρ_lt1
  have hG_cont : Continuous (fun θ : ℝ => G (circlePt 1 θ)) :=
    differentiableOn_log_one_add.continuousOn.comp_continuous hr_cont fun θ => by
      rw [Metric.mem_ball, dist_zero_right]
      have hw_le : ‖(ρ : ℂ) * circlePt 1 θ‖ = ρ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
          norm_circlePt zero_le_one θ, mul_one]
      exact (norm_rFun_le_norm_closedBall (by decide) α hinj hα hbn _ (by
        rw [Metric.mem_closedBall, dist_zero_right, hw_le]; exact hρ_lt1.le)).trans_lt
        (by rw [hw_le]; exact hρ_lt1)
  have hGtr_cont : Continuous (fun θ : ℝ => logRTruncEight α ρ (circlePt 1 θ)) := by
    unfold logRTruncEight
    refine continuous_finsetSum _ fun m _ => ?_
    exact (continuous_const : Continuous (fun _ : ℝ => (-1 : ℂ) ^ (m - 1) / (m : ℂ))).mul (hr_cont.pow m)
  have hiF : IntervalIntegrable (fun θ : ℝ => entropyRegIntegrand α ρ θ)
      MeasureTheory.volume 0 (2 * Real.pi) := by
    have hsum_c : Continuous (fun θ : ℝ =>
        ∑ m ∈ Finset.Icc (1 : ℕ) 8,
          ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * 2 *
            (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * (rFun α ((ρ : ℂ) * circlePt 1 θ)) ^ m).re) := by
      refine continuous_finsetSum _ fun m _ => ?_
      exact ((continuous_const : Continuous (fun _ : ℝ => ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * 2)).mul
        (Complex.continuous_re.comp
          ((Complex.continuous_ofReal.comp hb_cont).mul (hr_cont.pow m))))
    have hF_c : Continuous (fun θ : ℝ => entropyRegIntegrand α ρ θ) := by
      unfold entropyRegIntegrand
      exact (hb_cont.mul hlogq_cont).add hsum_c
    exact hF_c.intervalIntegrable 0 (2 * Real.pi)
  have hiG1 : IntervalIntegrable
      (fun θ : ℝ => 2 * (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * G (circlePt 1 θ)).re)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_const : Continuous (fun _ : ℝ => (2 : ℝ))).mul (Complex.continuous_re.comp
      ((Complex.continuous_ofReal.comp hb_cont).mul hG_cont))).intervalIntegrable 0 (2 * Real.pi)
  have hiG2 : IntervalIntegrable
      (fun θ : ℝ => 2 * (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * logRTruncEight α ρ (circlePt 1 θ)).re)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_const : Continuous (fun _ : ℝ => (2 : ℝ))).mul (Complex.continuous_re.comp
      ((Complex.continuous_ofReal.comp hb_cont).mul hGtr_cont))).intervalIntegrable 0 (2 * Real.pi)
  have hiΔ : IntervalIntegrable
      (fun θ : ℝ => (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * deltaEight α lam ((ρ : ℂ) * circlePt 1 θ)).re)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Complex.continuous_re.comp
      ((Complex.continuous_ofReal.comp hb_cont).mul hΔ_cont)).intervalIntegrable 0 (2 * Real.pi)
  have hiRHS : IntervalIntegrable (fun θ : ℝ => (∑ j : Fin 8, lam j) * ‖bFun α (circlePt 1 θ)‖ ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_const : Continuous (fun _ : ℝ => ∑ j : Fin 8, lam j)).mul hb_cont).intervalIntegrable 0 (2 * Real.pi)
  have hint_le := intervalIntegral.integral_mono (μ := MeasureTheory.volume) h2pi.le
    ((hiF.add (hiG1.sub hiG2)).add hiΔ) hiRHS hpt_θ
  rw [intervalIntegral.integral_add (hiF.add (hiG1.sub hiG2)) hiΔ,
    intervalIntegral.integral_add hiF (hiG1.sub hiG2),
    intervalIntegral.integral_sub hiG1 hiG2] at hint_le
  have hrhs_eq :
      (∫ u in (0 : ℝ)..(2 * Real.pi), (∑ j : Fin 8, lam j) * ‖bFun α (circlePt 1 u)‖ ^ 2) =
        (∑ j : Fin 8, lam j) * (∫ u in (0 : ℝ)..(2 * Real.pi), ‖bFun α (circlePt 1 u)‖ ^ 2) :=
    intervalIntegral.integral_const_mul (∑ j : Fin 8, lam j) _
  rw [hrhs_eq] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
  have hB_avg :
      (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖bFun α (circlePt 1 θ)‖ ^ 2) =
        ∑ k ∈ Finset.range 9, ‖bCoeff α k‖ ^ 2 := by
    have hb_eq : ∀ θ : ℝ, bFun α (circlePt 1 θ) =
        ∑ k ∈ Finset.range 9, bCoeff α k * (circlePt 1 θ) ^ k :=
      fun θ => bFun_eq_sum_bCoeff α (circlePt 1 θ)
    simp_rw [hb_eq]
    exact poly_circle_l2_eq (bCoeff α) 8
  have hG_diff_int :
      (1 / (2 * Real.pi)) *
        ((∫ θ in (0 : ℝ)..(2 * Real.pi),
            2 * (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * G (circlePt 1 θ)).re) -
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            2 * (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * logRTruncEight α ρ (circlePt 1 θ)).re)) = 0 := by
    dsimp [G]
    rw [mul_sub, hG_re, sub_self]
  have hrhs_tA :
      (1 / (2 * Real.pi)) *
        ((∑ j : Fin 8, lam j) * (∫ u in (0 : ℝ)..(2 * Real.pi), ‖bFun α (circlePt 1 u)‖ ^ 2)) =
        (∑ j : Fin 8, lam j) * (∑ k ∈ Finset.range 9, ‖bCoeff α k‖ ^ 2) := by
    rw [← mul_assoc, mul_comm (1 / (2 * Real.pi)), mul_assoc, hB_avg]
  linarith [hmul, hΔ_re, hG_diff_int, hrhs_tA]

/-- **Full-degree simple-root `2 / e` theorem for `n = 8`** (Xie Lemma 3.1, Corollary 3.2, and Lemma B.1):
if `α : Fin 8 → ℂ` are 8 distinct unit-circle atoms with `bCoeff α 8 = 1` and `lam : Fin 8 → ℝ`
are nonnegative Herglotz masses such that `exp(-H(z))` and `e^{-t} B(z)^2` have identical Taylor
coefficients through degree `8`, then `‖taylorCoeff (exp(-H)) 8‖ ≤ 2 / e`. -/
theorem simple_root_entropy_eight_le_two_div_e
    (α : Fin 8 → ℂ) (hinj : Function.Injective α)
    (hα : ∀ j : Fin 8, ‖α j‖ = 1) (hbn : bCoeff α 8 = 1)
    (lam : Fin 8 → ℝ) (hlam : ∀ j : Fin 8, 0 ≤ lam j)
    (hmatch : ∀ k ≤ 8,
      taylorCoeff
          (fun z => Complex.exp (-(∑ j : Fin 8, (lam j : ℂ) * ((1 + α j * z) / (1 - α j * z))))) k =
        taylorCoeff
          (fun z => ((Real.exp (-(∑ j : Fin 8, lam j)) : ℝ) : ℂ) * (bFun α z) ^ 2) k) :
    ‖taylorCoeff
        (fun z => Complex.exp (-(∑ j : Fin 8, (lam j : ℂ) * ((1 + α j * z) / (1 - α j * z))))) 8‖ ≤
      2 / Real.exp 1 := by
  let t : ℝ := ∑ j : Fin 8, lam j
  let A : ℝ := ∑ k ∈ Finset.range 9, ‖bCoeff α k‖ ^ 2
  have hA_pos : 0 < A := by
    dsimp [A]
    rw [Finset.sum_range_succ']
    have h0 : ‖bCoeff α 0‖ ^ 2 = 1 := by rw [bCoeff_zero]; norm_num
    have hrest : 0 ≤ ∑ k ∈ Finset.range 8, ‖bCoeff α (k + 1)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hΔ_tc : ∀ k ≤ 8, taylorCoeff (deltaEight α lam) k = 0 :=
    deltaEight_taylorCoeff_eq_zero α hα lam hmatch
  obtain ⟨R, hR, hqR⟩ := exists_radius_gt_one_qFun_ne_zero (by decide) α hinj hα hbn
  have hr_diff : DifferentiableOn ℂ (rFun α) (Metric.ball 0 R) :=
    (differentiable_qStarFun α).differentiableOn.div (differentiable_qFun α).differentiableOn hqR
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ => entropyRegIntegrand α p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    let z_map : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * circlePt 1 p.2
    have hz_cont : Continuous z_map :=
      (Complex.continuous_ofReal.comp continuous_fst).mul ((continuous_circlePt 1).comp continuous_snd)
    have hz_cb : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
        z_map p ∈ Metric.closedBall (0 : ℂ) 1 := by
      intro p hp
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp [z_map]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.1.1,
        norm_circlePt zero_le_one p.2, mul_one]
      exact hp.1.2
    have hz_ballR : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
        z_map p ∈ Metric.ball (0 : ℂ) R :=
      fun p hp => Metric.closedBall_subset_ball hR (hz_cb p hp)
    have hb_c : Continuous (fun p : ℝ × ℝ => ‖bFun α (circlePt 1 p.2)‖ ^ 2) :=
      ((((differentiable_bFun α).continuous.comp ((continuous_circlePt 1).comp continuous_snd)).norm).pow 2)
    have hlogq_c : ContinuousOn (fun p : ℝ × ℝ => Real.log (‖qFun α (z_map p)‖ ^ 2))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
      refine ContinuousOn.log
        ((((differentiable_qFun α).continuous.comp hz_cont).norm.pow 2).continuousOn) ?_
      intro p hp
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr
        (qFun_ne_zero_closedBall (by decide) α hinj hα hbn (z_map p) (hz_cb p hp)))
    have hr_c : ContinuousOn (fun p : ℝ × ℝ => rFun α (z_map p))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      hr_diff.continuousOn.comp hz_cont.continuousOn hz_ballR
    refine (hb_c.continuousOn.mul hlogq_c).add ?_
    refine continuousOn_finsetSum _ fun m _ => ?_
    exact continuousOn_const.mul (Continuous.comp_continuousOn Complex.continuous_re
      ((Complex.continuous_ofReal.comp hb_c).continuousOn.mul (hr_c.pow m)))
  have hF1_le : (1 / (2 * Real.pi)) *
      (∫ θ in (0 : ℝ)..(2 * Real.pi), entropyRegIntegrand α 1 θ) ≤ t * A :=
    integral_one_le_of_lt_one hF_cont fun ρ hρ0 hρ1 =>
      radial_entropy_bound_lt_one α hinj hα hbn lam hlam hΔ_tc hρ0 hρ1
  have hF1_split :
      (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), entropyRegIntegrand α 1 θ) =
        (1 / (2 * Real.pi)) *
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖bFun α (circlePt 1 θ)‖ ^ 2 * Real.log (‖qFun α (circlePt 1 θ)‖ ^ 2)) +
        ∑ m ∈ Finset.Icc (1 : ℕ) 8,
          ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * 2 *
            ((1 / (2 * Real.pi : ℂ)) *
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                ((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * (rFun α (circlePt 1 θ)) ^ m).re := by
    have hb_c : Continuous (fun θ : ℝ => ‖bFun α (circlePt 1 θ)‖ ^ 2) :=
      (((differentiable_bFun α).continuous.comp (continuous_circlePt 1)).norm).pow 2
    have hlogq_c : Continuous (fun θ : ℝ => Real.log (‖qFun α (circlePt 1 θ)‖ ^ 2)) := by
      refine Continuous.log ((((differentiable_qFun α).continuous.comp (continuous_circlePt 1)).norm).pow 2) ?_
      intro θ
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (qFun_ne_zero_closedBall (by decide) α hinj hα hbn
        (circlePt 1 θ) (by simpa [Metric.mem_closedBall, dist_zero_right] using (norm_circlePt zero_le_one θ).le)))
    have hr_c : Continuous (fun θ : ℝ => rFun α (circlePt 1 θ)) :=
      hr_diff.continuousOn.comp_continuous (continuous_circlePt 1)
        (fun θ => by rw [Metric.mem_ball, dist_zero_right, norm_circlePt zero_le_one θ]; exact hR)
    have hi1 : IntervalIntegrable
        (fun θ : ℝ => ‖bFun α (circlePt 1 θ)‖ ^ 2 * Real.log (‖qFun α (circlePt 1 θ)‖ ^ 2))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (hb_c.mul hlogq_c).intervalIntegrable _ _
    have hi2_m : ∀ m ∈ (Finset.Icc (1 : ℕ) 8),
        IntervalIntegrable
          (fun θ : ℝ =>
            ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * 2 *
              (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * (rFun α (circlePt 1 θ)) ^ m).re)
          MeasureTheory.volume 0 (2 * Real.pi) := by
      intro m _
      exact ((continuous_const : Continuous (fun _ : ℝ => ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * 2)).mul
        (Complex.continuous_re.comp
          ((Complex.continuous_ofReal.comp hb_c).mul (hr_c.pow m)))).intervalIntegrable 0 (2 * Real.pi)
    have hi2 : IntervalIntegrable
        (fun θ : ℝ =>
          ∑ m ∈ Finset.Icc (1 : ℕ) 8,
            ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * 2 *
              (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * (rFun α (circlePt 1 θ)) ^ m).re)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      IntervalIntegrable.sum (Finset.Icc (1 : ℕ) 8) hi2_m
    have hF1_eq : (fun θ : ℝ => entropyRegIntegrand α 1 θ) =
        fun θ : ℝ =>
          ‖bFun α (circlePt 1 θ)‖ ^ 2 * Real.log (‖qFun α (circlePt 1 θ)‖ ^ 2) +
            ∑ m ∈ Finset.Icc (1 : ℕ) 8,
              ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * 2 *
                (((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * (rFun α (circlePt 1 θ)) ^ m).re := by
      funext θ; unfold entropyRegIntegrand; simp
    rw [hF1_eq, intervalIntegral.integral_add hi1 hi2, mul_add,
      intervalIntegral.integral_finsetSum hi2_m, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_const_mul]
    have him : IntervalIntegrable
        (fun θ : ℝ => ((‖bFun α (circlePt 1 θ)‖ ^ 2 : ℝ) : ℂ) * (rFun α (circlePt 1 θ)) ^ m)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      ((Complex.continuous_ofReal.comp hb_c).mul (hr_c.pow m)).intervalIntegrable _ _
    have hre_m := intervalIntegral.intervalIntegral_re him
    simp only [RCLike.re_to_complex] at hre_m
    rw [hre_m]
    have hc : (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hJ_ge := jensen_part_ge (by decide) α hinj hα hbn
  have hI_ge := remainder_part_eight_ge α hinj hα hbn
  have hentropy : A * Real.log (A / 2) + A ≤ t * A := by
    dsimp [A] at hJ_ge hI_ge ⊢
    linarith [hF1_le, hF1_split, hJ_ge, hI_ge]
  have hlog_le : Real.log (A / 2) ≤ t - 1 := by
    have hmul : A * (Real.log (A / 2) + 1) ≤ A * t := by linarith
    have h1 := le_of_mul_le_mul_left hmul hA_pos
    linarith
  have hA_half_le : A / 2 ≤ Real.exp (t - 1) := by
    rw [← Real.exp_log (show 0 < A / 2 by positivity)]
    exact Real.exp_le_exp.mpr hlog_le
  have hexp_bound : Real.exp (-t) * A ≤ 2 / Real.exp 1 := by
    calc
      Real.exp (-t) * A = 2 * Real.exp (-t) * (A / 2) := by ring
      _ ≤ 2 * Real.exp (-t) * Real.exp (t - 1) :=
          mul_le_mul_of_nonneg_left hA_half_le (by positivity)
      _ = 2 * Real.exp (-t + (t - 1)) := by rw [mul_assoc, ← Real.exp_add]
      _ = 2 * Real.exp (-1) := by ring_nf
      _ = 2 / Real.exp 1 := by rw [Real.exp_neg, div_eq_mul_inv]
  have htc_f8 :
      taylorCoeff (fun z => Complex.exp (-herglotzEight α lam z)) 8 =
        ((Real.exp (-t) * A : ℝ) : ℂ) := by
    have hfun_eq : (fun z => Complex.exp (-herglotzEight α lam z)) =
        fun z => Complex.exp (-(∑ j : Fin 8, (lam j : ℂ) * ((1 + α j * z) / (1 - α j * z)))) := rfl
    rw [hfun_eq, hmatch 8 le_rfl]
    have hB2_diff : DifferentiableOn ℂ (fun z => (bFun α z) ^ 2) (Metric.ball 0 2) :=
      ((differentiable_bFun α).pow 2).differentiableOn
    rw [taylorCoeff_const_mul_of_ball _ zero_lt_two hB2_diff 8,
      taylorCoeff_bFun_sq_general α hα, hbn, one_mul, Complex.ofReal_mul]
  change ‖taylorCoeff (fun z => Complex.exp (-herglotzEight α lam z)) 8‖ ≤ 2 / Real.exp 1
  rw [htc_f8, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact hexp_bound

end TruthMines.KrzyzEighthExact
