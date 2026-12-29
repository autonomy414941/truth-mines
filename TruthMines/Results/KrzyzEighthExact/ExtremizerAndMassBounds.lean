module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TruthMines.Results.KrzyzUniformBound.SlopeDistribution
public import TruthMines.Results.KrzyzEighthExact.OneDimTables

/-!
# Fejér–Riesz Factorization, Stationary Mass Bounds, and Reduction to Deficient Support

This module proves:

* `fejer_riesz_poly`: algebraic Fejér–Riesz factorization on `𝕋` via `IsAlgClosed ℂ` induction.
* `kktPoly_re_eq_norm_sq`: for an extremal `AtomicConfig`, `(kktPoly (atomicInner cfg) w).re = ‖q.eval w‖^2`
  on `𝕋` for a polynomial `q` of degree `≤ 8` vanishing at every atom `cfgAtom cfg j`.
* `stationary_phase_identity`: away from the atoms,
  `atomicSlope cfg θ * ‖q.eval (e^{-iθ})‖^2 = 8 * ‖q.eval (e^{-iθ})‖^2 - D_h(e^{-iθ})`.
* `extremizer_mass_ge_one_eighth`: every atom of a non-`2/e`-bounded extremizer satisfies `1 / 8 ≤ cfg.mass j`.
* `extremizer_total_mass_ge_eight_div_N`: every such extremizer satisfies `8 / cfg.N ≤ ∑ j, cfg.mass j`.
* `extremizer_N_eq_eight_impossible`: `cfg.N = 8` is impossible via `simple_root_entropy_eight_le_two_div_e`.
* `krzyz_eighth_of_deficient_support_bound`: reduces `KrzyzEighthCoefficientConjecture` strictly to
  `3 ≤ cfg.N ≤ 7` with `1 / 8 ≤ cfg.mass j` and `8 / cfg.N ≤ ∑ j, cfg.mass j < 7 / 2`.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace TruthMines.Results.KrzyzEighthExact

/-! ## Algebraic Fejér–Riesz factorization on `𝕋` -/

private lemma conj_eq_inv_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    conj z = z⁻¹ := by
  have h1 : conj z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  exact eq_inv_of_mul_eq_one_left h1

private lemma unit_circle_infinite : ({z : ℂ | ‖z‖ = 1} : Set ℂ).Infinite := by
  have hinj : Set.InjOn (fun θ : ℝ => Complex.exp (θ * Complex.I)) (Set.Ioo 0 1) := by
    intro a ha b hb hab
    rw [Complex.exp_eq_exp_iff_exists_int] at hab
    obtain ⟨n, hn⟩ := hab
    have him : a = b + (n : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simp [mul_assoc] at this
      linarith
    have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hn0 : n = 0 := by
      by_contra hne
      rcases Set.mem_Ioo.mp ha with ⟨ha0, ha1⟩
      rcases Set.mem_Ioo.mp hb with ⟨hb0, hb1⟩
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h2 : |a - b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have h3 : |a - b| = |(n : ℝ)| * (2 * Real.pi) := by
        rw [show a - b = (n : ℝ) * (2 * Real.pi) by linarith, abs_mul,
          abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith
    subst hn0; simpa using him
  have hsub : (fun θ : ℝ => Complex.exp (θ * Complex.I)) '' Set.Ioo 0 1 ⊆ {z : ℂ | ‖z‖ = 1} := by
    rintro z ⟨θ, _, rfl⟩
    exact Complex.norm_exp_ofReal_mul_I θ
  exact ((Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).image hinj).mono hsub

private lemma poly_self_reciprocal_coeffs (d : ℕ) (Q : Polynomial ℂ)
    (hdeg : Q.natDegree ≤ 2 * d)
    (hreal : ∀ z : ℂ, ‖z‖ = 1 → ∃ x : ℝ, 0 ≤ x ∧ Q.eval z = (x : ℂ) * z ^ d) :
    ∀ k : ℕ, k ≤ 2 * d → Q.coeff (2 * d - k) = conj (Q.coeff k) := by
  let Qstar : Polynomial ℂ :=
    ∑ k ∈ Finset.range (2 * d + 1), Polynomial.C (conj (Q.coeff (2 * d - k))) * Polynomial.X ^ k
  have hvanish : ∀ z : ℂ, ‖z‖ = 1 → (Qstar - Q).eval z = 0 := by
    intro z hz
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
    have hz_inv : conj z = z⁻¹ := conj_eq_inv_of_norm_eq_one hz
    obtain ⟨x, _, hx⟩ := hreal z hz
    have hQ_sum : Q.eval z = ∑ k ∈ Finset.range (2 * d + 1), Q.coeff k * z ^ k := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    have hQstar_sum : Qstar.eval z =
        ∑ k ∈ Finset.range (2 * d + 1), conj (Q.coeff (2 * d - k)) * z ^ k := by
      dsimp [Qstar]
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hQ_conj : conj (Q.eval z) = (x : ℂ) * z ^ (- (d : ℤ)) := by
      rw [hx, map_mul, Complex.conj_ofReal, map_pow, hz_inv, inv_pow, zpow_neg, zpow_natCast]
    have hQ_eq : Q.eval z = z ^ (2 * d) * conj (Q.eval z) := by
      rw [hQ_conj, hx, mul_left_comm, ← zpow_natCast z (2 * d), ← zpow_add₀ hz_ne, ← zpow_natCast z d]
      congr 2; omega
    have hQstar_eq : Qstar.eval z = z ^ (2 * d) * conj (Q.eval z) := by
      rw [hQ_sum, map_sum]
      have hmul : z ^ (2 * d) * ∑ k ∈ Finset.range (2 * d + 1), conj (Q.coeff k * z ^ k) =
          ∑ k ∈ Finset.range (2 * d + 1), conj (Q.coeff k) * z ^ (2 * d - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk2d : k ≤ 2 * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [map_mul, map_pow, hz_inv, inv_pow]
        have hpow : z ^ (2 * d) * (z ^ k)⁻¹ = z ^ (2 * d - k) := by
          rw [← div_eq_mul_inv, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hz_ne, ← zpow_natCast]
          congr 1; omega
        rw [mul_left_comm, hpow, mul_comm]
      rw [hmul, hQstar_sum]
      rw [← Finset.sum_range_reflect (fun k => conj (Q.coeff k) * z ^ (2 * d - k)) (2 * d + 1)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk2d : k ≤ 2 * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : 2 * d + 1 - 1 - k = 2 * d - k := by omega
      rw [hsub, show 2 * d - (2 * d - k) = k by omega]
    rw [Polynomial.eval_sub, hQstar_eq, ← hQ_eq, sub_self]
  have hzero : Qstar - Q = 0 := by
    by_contra hne
    have hsub : {z : ℂ | ‖z‖ = 1} ⊆ ((Qstar - Q).roots.toFinset : Set ℂ) := by
      intro z hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact hvanish z hz
    exact unit_circle_infinite ((Qstar - Q).roots.toFinset.finite_toSet.subset hsub)
  intro k hk
  have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff k) (sub_eq_zero.mp hzero)
  have hcs : Qstar.coeff k = conj (Q.coeff (2 * d - k)) := by
    dsimp [Qstar]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [Nat.lt_succ_of_le hk]
  rw [hcs] at hcoeff
  simpa using congrArg conj hcoeff

private lemma poly_eval_inv_conj_zero {d : ℕ} {Q : Polynomial ℂ}
    (hdeg : Q.natDegree ≤ 2 * d)
    (hrec : ∀ k : ℕ, k ≤ 2 * d → Q.coeff (2 * d - k) = conj (Q.coeff k))
    {α : ℂ} (hα_ne : α ≠ 0) (hroot : Q.eval α = 0) :
    Q.eval (conj α)⁻¹ = 0 := by
  have hconj_ne : conj α ≠ 0 := by simpa using hα_ne
  have hsum : Q.eval (conj α)⁻¹ =
      (conj α)⁻¹ ^ (2 * d) * conj (Q.eval α) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), map_sum, Finset.mul_sum]
    rw [← Finset.sum_range_reflect (fun k => (conj α)⁻¹ ^ (2 * d) * conj (Q.coeff k * α ^ k)) (2 * d + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk2d : k ≤ 2 * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : 2 * d + 1 - 1 - k = 2 * d - k := by omega
    rw [hsub, hrec k hk2d, map_mul, Complex.conj_conj, map_pow]
    have hpow : (conj α)⁻¹ ^ (2 * d) * conj α ^ (2 * d - k) = (conj α)⁻¹ ^ k := by
      rw [inv_pow, inv_pow, ← zpow_natCast (conj α) (2 * d), ← zpow_neg,
        ← zpow_natCast (conj α) (2 * d - k), ← zpow_add₀ hconj_ne,
        ← zpow_natCast (conj α) k, ← zpow_neg]
      congr 1; omega
    rw [← mul_assoc, mul_comm ((conj α)⁻¹ ^ (2 * d)) (Q.coeff k), mul_assoc, hpow]
  rw [hsum, hroot, map_zero, mul_zero]

private lemma unit_circle_double_root_of_nonneg (d : ℕ) (Q : Polynomial ℂ)
    (hreal : ∀ z : ℂ, ‖z‖ = 1 → ∃ x : ℝ, 0 ≤ x ∧ Q.eval z = (x : ℂ) * z ^ d)
    {α : ℂ} (hα : ‖α‖ = 1) (hroot : Q.eval α = 0) :
    (Polynomial.X - Polynomial.C α) ^ 2 ∣ Q := by
  obtain ⟨Q1, hQ1⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  suffices hQ1_root : Q1.eval α = 0 by
    obtain ⟨Q2, hQ2⟩ := Polynomial.dvd_iff_isRoot.mpr hQ1_root
    exact ⟨Q2, by rw [hQ1, hQ2]; ring⟩
  by_contra hQ1_ne
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : ℝ, Complex.exp ((θ₀ : ℂ) * Complex.I) = α :=
    ⟨Complex.arg α, by simpa [hα] using Complex.norm_mul_exp_arg_mul_I α⟩
  let G : ℂ → ℂ := fun w => Complex.exp (w * Complex.I)
  have hG0 : G (θ₀ : ℂ) = α := hθ₀
  have hG_d : HasDerivAt G (Complex.I * α) (θ₀ : ℂ) := by
    have h1 : HasDerivAt (fun w : ℂ => w * Complex.I) (1 * Complex.I) (θ₀ : ℂ) :=
      (hasDerivAt_id (θ₀ : ℂ)).mul_const Complex.I
    have hc := h1.cexp
    rw [one_mul, show Complex.exp ((θ₀ : ℂ) * Complex.I) = α from hθ₀, mul_comm] at hc
    exact hc
  have hF_C : HasDerivAt (fun w : ℂ => (G w - α) * Q1.eval (G w))
      ((Complex.I * α) * Q1.eval α) (θ₀ : ℂ) := by
    have hlin : HasDerivAt (fun w : ℂ => G w - α) (Complex.I * α) (θ₀ : ℂ) :=
      hG_d.sub_const α
    have hq : HasDerivAt (fun w : ℂ => Q1.eval (G w))
        (Q1.derivative.eval (G (θ₀ : ℂ)) * (Complex.I * α)) (θ₀ : ℂ) :=
      (Q1.hasDerivAt (G (θ₀ : ℂ))).comp (θ₀ : ℂ) hG_d
    have hmul := hlin.mul hq
    change HasDerivAt (fun w : ℂ => (G w - α) * Q1.eval (G w)) _ (θ₀ : ℂ) at hmul
    rw [hG0, sub_self, zero_mul, add_zero] at hmul
    exact hmul
  have he_C : HasDerivAt (fun w : ℂ => Complex.exp (-((d : ℤ) * w * Complex.I)))
      (Complex.exp (-((d : ℤ) * (θ₀ : ℂ) * Complex.I)) * (-((d : ℤ) * 1 * Complex.I))) (θ₀ : ℂ) := by
    have h1 : HasDerivAt (fun w : ℂ => -((d : ℤ) * w * Complex.I))
        (-((d : ℤ) * 1 * Complex.I)) (θ₀ : ℂ) :=
      (((hasDerivAt_id (θ₀ : ℂ)).const_mul ((d : ℤ) : ℂ)).mul_const Complex.I).neg
    exact h1.cexp
  let Φ : ℝ → ℂ := fun θ => Q.eval (G (θ : ℂ)) * Complex.exp (-((d : ℤ) * (θ : ℂ) * Complex.I))
  have hΦ_real : ∀ θ : ℝ, ∃ x : ℝ, 0 ≤ x ∧ Φ θ = (x : ℂ) := by
    intro θ
    have hg_norm : ‖G (θ : ℂ)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    obtain ⟨x, hx0, hx⟩ := hreal (G (θ : ℂ)) hg_norm
    refine ⟨x, hx0, ?_⟩
    dsimp [Φ]
    rw [hx, mul_assoc, show G (θ : ℂ) ^ d = Complex.exp ((d : ℤ) * (θ : ℂ) * Complex.I) by
      simp [G, ← Complex.exp_nat_mul]; ring_nf]
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hΦ_d : HasDerivAt Φ
      (Q1.eval α * (Complex.I * α) * Complex.exp (-((d : ℤ) * (θ₀ : ℂ) * Complex.I))) θ₀ := by
    have hHC : HasDerivAt
        (fun w : ℂ => ((G w - α) * Q1.eval (G w)) * Complex.exp (-((d : ℤ) * w * Complex.I)))
        (Q1.eval α * (Complex.I * α) * Complex.exp (-((d : ℤ) * (θ₀ : ℂ) * Complex.I))) (θ₀ : ℂ) := by
      have hmul := hF_C.mul he_C
      change HasDerivAt
        (fun w : ℂ => ((G w - α) * Q1.eval (G w)) * Complex.exp (-((d : ℤ) * w * Complex.I))) _ (θ₀ : ℂ) at hmul
      rw [hG0, sub_self, zero_mul, zero_mul, add_zero, mul_comm (Complex.I * α) (Q1.eval α)] at hmul
      exact hmul
    have hHR := hHC.comp_ofReal
    have hfun : (fun x : ℝ => ((G (x : ℂ) - α) * Q1.eval (G (x : ℂ))) *
        Complex.exp (-((d : ℤ) * (x : ℂ) * Complex.I))) = Φ := by
      funext θ
      dsimp [Φ]
      rw [hQ1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rwa [hfun] at hHR
  let φ : ℝ → ℝ := fun θ => (Φ θ).re
  have hφ_d : HasDerivAt φ
      (Q1.eval α * (Complex.I * α) * Complex.exp (-((d : ℤ) * (θ₀ : ℂ) * Complex.I))).re θ₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ₀ hΦ_d
  have hφ_min : IsLocalMin φ θ₀ := by
    filter_upwards with θ
    obtain ⟨x, hx0, hx⟩ := hΦ_real θ
    have h0 : φ θ₀ = 0 := by
      dsimp [φ, Φ]
      rw [hG0, hQ1]
      simp
    rw [h0]
    dsimp [φ]
    rw [hx, Complex.ofReal_re]
    exact hx0
  have hder0 : (Q1.eval α * (Complex.I * α) * Complex.exp (-((d : ℤ) * (θ₀ : ℂ) * Complex.I))).re = 0 :=
    hφ_min.hasDerivAt_eq_zero hφ_d
  have him0 : (Q1.eval α * (Complex.I * α) * Complex.exp (-((d : ℤ) * (θ₀ : ℂ) * Complex.I))).im = 0 := by
    have him_d : HasDerivAt (fun θ : ℝ => (Φ θ).im)
        (Q1.eval α * (Complex.I * α) * Complex.exp (-((d : ℤ) * (θ₀ : ℂ) * Complex.I))).im θ₀ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ₀ hΦ_d
    have him_const : (fun θ : ℝ => (Φ θ).im) = fun _ => 0 := by
      funext θ
      obtain ⟨x, _, hx⟩ := hΦ_real θ
      rw [hx, Complex.ofReal_im]
    rw [him_const] at him_d
    exact (hasDerivAt_const θ₀ (0 : ℝ)).unique him_d |>.symm
  have hc0 : Q1.eval α * (Complex.I * α) * Complex.exp (-((d : ℤ) * θ₀ * Complex.I)) = 0 :=
    Complex.ext hder0 him0
  have hα_ne : α ≠ 0 := norm_ne_zero_iff.mp (by rw [hα]; exact one_ne_zero)
  have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
  have hexp_ne : Complex.exp (-((d : ℤ) * θ₀ * Complex.I)) ≠ 0 := Complex.exp_ne_zero _
  rcases mul_eq_zero.mp hc0 with h1 | h2
  · rcases mul_eq_zero.mp h1 with hq | hia
    · exact hQ1_ne hq
    · rcases mul_eq_zero.mp hia with hi | ha
      · exact hI_ne hi
      · exact hα_ne ha
  · exact hexp_ne h2

/-- **Algebraic Fejér–Riesz Factorization on `𝕋`**:
if `Q : Polynomial ℂ` has degree `≤ 2 * d` and `Q(z) * z^{-d} ∈ ℝ_{≥ 0}` for all `z ∈ 𝕋`,
then there exists `q : Polynomial ℂ` with `q.natDegree ≤ d` such that
`Q(z) = ‖q(z)‖^2 * z^d` for all `z ∈ 𝕋`. -/
theorem fejer_riesz_poly :
    ∀ (d : ℕ) (Q : Polynomial ℂ),
      Q.natDegree ≤ 2 * d →
      (∀ z : ℂ, ‖z‖ = 1 → ∃ x : ℝ, 0 ≤ x ∧ Q.eval z = (x : ℂ) * z ^ d) →
      ∃ q : Polynomial ℂ, q.natDegree ≤ d ∧
        ∀ z : ℂ, ‖z‖ = 1 → Q.eval z = ((‖q.eval z‖ ^ 2 : ℝ) : ℂ) * z ^ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro Q hdeg hreal
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hdeg0 : Q.natDegree = 0 := by omega
      rw [Polynomial.natDegree_eq_zero] at hdeg0
      rcases hdeg0 with ⟨c, rfl⟩
      obtain ⟨x, hx0, hx⟩ := hreal 1 (by norm_num)
      simp only [Polynomial.eval_C, pow_zero, mul_one] at hx
      refine ⟨Polynomial.C (Real.sqrt x : ℂ), by simp, fun z _ => ?_⟩
      simp only [Polynomial.eval_C, pow_zero, mul_one, hx, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg x), Real.sq_sqrt hx0]
    · by_cases hQ0 : Q = 0
      · subst hQ0
        exact ⟨0, by simp, fun z _ => by simp⟩
      · have hrec := poly_self_reciprocal_coeffs d Q hdeg hreal
        by_cases hc0 : Q.coeff 0 = 0
        · have hc2d : Q.coeff (2 * d) = 0 := by
            have := hrec 0 (by omega)
            simpa [hc0] using this
          have hX_dvd : Polynomial.X ∣ Q := by
            rw [Polynomial.X_dvd_iff]; exact hc0
          obtain ⟨Q1, hQ1⟩ := hX_dvd
          have hQ1_ne : Q1 ≠ 0 := by intro h; rw [h, mul_zero] at hQ1; exact hQ0 hQ1
          have hQ_lt : Q.natDegree < 2 * d := by
            refine lt_of_le_of_ne hdeg ?_
            intro heq
            have hlc := Polynomial.leadingCoeff_ne_zero.mpr hQ0
            rw [Polynomial.leadingCoeff, heq, hc2d] at hlc
            exact hlc rfl
          have hQ1_deg : Q1.natDegree ≤ 2 * (d - 1) := by
            have h1 : Q.natDegree = Q1.natDegree + 1 := by
              rw [hQ1, Polynomial.natDegree_X_mul hQ1_ne]
            omega
          have hQ1_real : ∀ z : ℂ, ‖z‖ = 1 →
              ∃ x : ℝ, 0 ≤ x ∧ Q1.eval z = (x : ℂ) * z ^ (d - 1) := by
            intro z hz
            have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
            obtain ⟨x, hx0, hx⟩ := hreal z hz
            refine ⟨x, hx0, ?_⟩
            have h1 : z * Q1.eval z = (x : ℂ) * z ^ d := by
              simpa [hQ1] using hx
            have hzd : z ^ d = z * z ^ (d - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hd_pos]
            rw [hzd, mul_left_comm] at h1
            exact mul_left_cancel₀ hz_ne h1
          obtain ⟨q, hq_deg, hq_eq⟩ := ih (d - 1) (by omega) Q1 hQ1_deg hQ1_real
          refine ⟨q, hq_deg.trans (Nat.sub_le d 1), fun z hz => ?_⟩
          rw [hQ1, Polynomial.eval_mul, Polynomial.eval_X, hq_eq z hz]
          have hzd : z ^ d = z * z ^ (d - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hd_pos]
          rw [hzd]; ring
        · have hc2d_ne : Q.coeff (2 * d) ≠ 0 := by
            have := hrec 0 (by omega)
            rw [Nat.sub_zero] at this
            rw [this]
            simpa using hc0
          have hdeg_eq : Q.natDegree = 2 * d :=
            le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero hc2d_ne)
          have hdeg_pos : 0 < Q.natDegree := by omega
          obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root Q (ne_of_gt (by
            rw [Polynomial.degree_eq_natDegree hQ0]; exact_mod_cast hdeg_pos))
          have hα_ne : α ≠ 0 := by
            intro h
            rw [h, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero] at hα_root
            exact hc0 hα_root
          have hfac_dvd : (Polynomial.X - Polynomial.C α) * (1 - Polynomial.C (conj α) * Polynomial.X) ∣ Q := by
            by_cases hnorm : ‖α‖ = 1
            · have hdvd2 := unit_circle_double_root_of_nonneg d Q hreal hnorm hα_root
              have hlin : (Polynomial.X - Polynomial.C α) * (1 - Polynomial.C (conj α) * Polynomial.X) =
                  -Polynomial.C (conj α) * (Polynomial.X - Polynomial.C α) ^ 2 := by
                have h1 : conj α * α = 1 := by
                  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
                  norm_num
                calc
                  (Polynomial.X - Polynomial.C α) * (1 - Polynomial.C (conj α) * Polynomial.X)
                      = (Polynomial.X - Polynomial.C α) * (Polynomial.C (conj α * α) - Polynomial.C (conj α) * Polynomial.X) := by
                        rw [h1, map_one]
                  _ = -Polynomial.C (conj α) * (Polynomial.X - Polynomial.C α) ^ 2 := by
                        rw [map_mul]; ring
              rw [hlin]
              obtain ⟨R, hR⟩ := hdvd2
              refine ⟨-Polynomial.C α * R, ?_⟩
              have h1 : conj α * α = 1 := by
                rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
              calc Q = (Polynomial.X - Polynomial.C α) ^ 2 * R := hR
                _ = (Polynomial.C (conj α) * Polynomial.C α) * (Polynomial.X - Polynomial.C α) ^ 2 * R := by
                  rw [← Polynomial.C_mul, h1, Polynomial.C_1, one_mul]
                _ = (-Polynomial.C (conj α) * (Polynomial.X - Polynomial.C α) ^ 2) * (-Polynomial.C α * R) := by
                  ring
            · have hroot2 : Q.eval (conj α)⁻¹ = 0 :=
                poly_eval_inv_conj_zero hdeg hrec hα_ne hα_root
              have hne_roots : α ≠ (conj α)⁻¹ := by
                intro heq
                apply hnorm
                have h1 : α * conj α = 1 :=
                  (congrArg (· * conj α) heq).trans (inv_mul_cancel₀ (by simpa using hα_ne))
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
                have hsq : ‖α‖ ^ 2 = 1 := by exact_mod_cast congrArg Complex.re h1
                nlinarith [norm_nonneg α]
              have hdvd1 : Polynomial.X - Polynomial.C α ∣ Q := Polynomial.dvd_iff_isRoot.mpr hα_root
              obtain ⟨R1, hR1⟩ := hdvd1
              have hR1_root : R1.eval (conj α)⁻¹ = 0 := by
                have h0 := hroot2
                rw [hR1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
                rcases mul_eq_zero.mp h0 with hsub | hR
                · exfalso; exact hne_roots (sub_eq_zero.mp hsub).symm
                · exact hR
              obtain ⟨R2, hR2⟩ := Polynomial.dvd_iff_isRoot.mpr hR1_root
              refine ⟨-Polynomial.C (conj α)⁻¹ * R2, ?_⟩
              have hconj_ne : conj α ≠ 0 := by simpa using hα_ne
              calc
                Q = (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C (conj α)⁻¹) * R2 := by
                  rw [hR1, hR2, mul_assoc]
                _ = (Polynomial.X - Polynomial.C α) * (1 - Polynomial.C (conj α) * Polynomial.X) *
                      (-Polynomial.C (conj α)⁻¹ * R2) := by
                  have hlin : (1 - Polynomial.C (conj α) * Polynomial.X) * (-Polynomial.C (conj α)⁻¹) =
                      Polynomial.X - Polynomial.C (conj α)⁻¹ := by
                    calc (1 - Polynomial.C (conj α) * Polynomial.X) * (-Polynomial.C (conj α)⁻¹)
                        = -Polynomial.C (conj α)⁻¹ +
                            (Polynomial.C (conj α) * Polynomial.C (conj α)⁻¹) * Polynomial.X := by ring
                      _ = Polynomial.X - Polynomial.C (conj α)⁻¹ := by
                        rw [← Polynomial.C_mul, mul_inv_cancel₀ hconj_ne, Polynomial.C_1]; ring
                  rw [mul_assoc (Polynomial.X - Polynomial.C α) (1 - Polynomial.C (conj α) * Polynomial.X),
                    ← mul_assoc (1 - Polynomial.C (conj α) * Polynomial.X), hlin, mul_assoc]
          obtain ⟨Q1, hQ1⟩ := hfac_dvd
          have hQ1_ne : Q1 ≠ 0 := by intro h; rw [h, mul_zero] at hQ1; exact hQ0 hQ1
          have hfac_deg : ((Polynomial.X - Polynomial.C α) * (1 - Polynomial.C (conj α) * Polynomial.X)).natDegree = 2 := by
            have h1 : (Polynomial.X - Polynomial.C α).natDegree = 1 := Polynomial.natDegree_X_sub_C α
            have h2 : (1 - Polynomial.C (conj α) * Polynomial.X).natDegree = 1 := by
              rw [show (1 - Polynomial.C (conj α) * Polynomial.X) =
                  Polynomial.C (-conj α) * Polynomial.X + Polynomial.C 1 by simp; ring]
              exact Polynomial.natDegree_linear (by simpa using hα_ne)
            rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α)
              (by intro h; have := congrArg Polynomial.natDegree h; rw [h2, Polynomial.natDegree_zero] at this; exact one_ne_zero this), h1, h2]
          have hQ1_deg : Q1.natDegree ≤ 2 * (d - 1) := by
            have hfac_ne : (Polynomial.X - Polynomial.C α) * (1 - Polynomial.C (conj α) * Polynomial.X) ≠ 0 :=
              mul_ne_zero (Polynomial.X_sub_C_ne_zero α) (by
                intro h
                have := congrArg (fun p : Polynomial ℂ => p.eval 0) h
                simp at this)
            have h1 : Q.natDegree = 2 + Q1.natDegree := by
              rw [hQ1, Polynomial.natDegree_mul hfac_ne hQ1_ne, hfac_deg]
            omega
          have hfac_eval : ∀ z : ℂ, ‖z‖ = 1 →
              ((Polynomial.X - Polynomial.C α) * (1 - Polynomial.C (conj α) * Polynomial.X)).eval z =
                ((‖z - α‖ ^ 2 : ℝ) : ℂ) * z := by
            intro z hz
            have hz_inv : conj z = z⁻¹ := conj_eq_inv_of_norm_eq_one hz
            have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
            simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
              Polynomial.eval_X, Polynomial.eval_C]
            have hnorm_sq : ((‖z - α‖ ^ 2 : ℝ) : ℂ) = (z - α) * (z⁻¹ - conj α) := by
              rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, hz_inv]
            calc (z - α) * (1 - conj α * z)
                = (z - α) * (z * z⁻¹ - conj α * z) := by rw [mul_inv_cancel₀ hz_ne]
              _ = (z - α) * (z⁻¹ - conj α) * z := by ring
              _ = ((‖z - α‖ ^ 2 : ℝ) : ℂ) * z := by rw [hnorm_sq]
          have hQ1_real : ∀ z : ℂ, ‖z‖ = 1 →
              ∃ x : ℝ, 0 ≤ x ∧ Q1.eval z = (x : ℂ) * z ^ (d - 1) := by
            intro z hz
            have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
            obtain ⟨x, hx0, hx⟩ := hreal z hz
            by_cases hza : z = α
            · subst hza
              let m : ℕ := d - 1
              have hlim : Filter.Tendsto (fun ε : ℝ => Q1.eval (z * Complex.exp ((ε : ℂ) * Complex.I)) *
                  (z * Complex.exp ((ε : ℂ) * Complex.I)) ^ (-(m : ℤ)))
                  (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
                  (nhds (Q1.eval z * z ^ (-(m : ℤ)))) := by
                have hge : Continuous (fun ε : ℝ => z * Complex.exp ((ε : ℂ) * Complex.I)) :=
                  continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).cexp)
                have hge0 : z * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = z := by simp
                have h1 : Filter.Tendsto (fun ε : ℝ => Q1.eval (z * Complex.exp ((ε : ℂ) * Complex.I)))
                    (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (Q1.eval z)) := by
                  have := (Q1.continuous.comp hge).continuousAt (x := (0 : ℝ)) |>.tendsto
                  rw [Function.comp_apply, hge0] at this
                  exact this.mono_left nhdsWithin_le_nhds
                have h2 : Filter.Tendsto (fun ε : ℝ => (z * Complex.exp ((ε : ℂ) * Complex.I)) ^ (-(m : ℤ)))
                    (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (z ^ (-(m : ℤ)))) := by
                  have hc : ContinuousAt (fun w : ℂ => w ^ (-(m : ℤ)))
                      (z * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
                    rw [hge0]
                    exact continuousAt_zpow₀ z _ (Or.inl hα_ne)
                  have := (hc.comp (f := fun ε : ℝ => z * Complex.exp ((ε : ℂ) * Complex.I)) hge.continuousAt).tendsto
                  rw [Function.comp_apply, hge0] at this
                  exact this.mono_left nhdsWithin_le_nhds
                exact h1.mul h2
              have hev : ∀ᶠ (ε : ℝ) in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
                  ∃ y : ℝ, 0 ≤ y ∧
                    Q1.eval (z * Complex.exp ((ε : ℂ) * Complex.I)) *
                      (z * Complex.exp ((ε : ℂ) * Complex.I)) ^ (-(m : ℤ)) = (y : ℂ) := by
                filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
                rcases Set.mem_Ioo.mp hε with ⟨hε0, hε1⟩
                let w : ℂ := z * Complex.exp ((ε : ℂ) * Complex.I)
                have hw_norm : ‖w‖ = 1 := by
                  dsimp [w]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, hz]
                have hw_ne_α : w ≠ z := by
                  intro heqw
                  have h1 : Complex.exp ((ε : ℂ) * Complex.I) = 1 := by
                    simpa [w] using mul_left_cancel₀ hα_ne (heqw.trans (mul_one z).symm)
                  rw [Complex.exp_eq_one_iff] at h1
                  obtain ⟨n, hn⟩ := h1
                  have him : ε = (n : ℝ) * (2 * Real.pi) := by
                    have := congrArg Complex.im hn
                    simp [mul_assoc] at this
                    linarith
                  have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
                  have hn0 : n = 0 := by
                    by_contra hne
                    have h1n : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
                    have h2e : |ε| = |(n : ℝ)| * (2 * Real.pi) := by
                      rw [him, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
                    rw [abs_of_pos hε0] at h2e
                    nlinarith
                  subst hn0; simp at him; linarith
                obtain ⟨xw, hxw0, hxw⟩ := hreal w hw_norm
                have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; exact one_ne_zero)
                have hnw : ‖w - z‖ ^ 2 > 0 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne_α))
                refine ⟨xw / ‖w - z‖ ^ 2, div_nonneg hxw0 hnw.le, ?_⟩
                have hmul_eq : ((‖w - z‖ ^ 2 : ℝ) : ℂ) * w * Q1.eval w = (xw : ℂ) * w ^ d := by
                  rw [← hfac_eval w hw_norm, ← Polynomial.eval_mul, ← hQ1, hxw]
                have hwd : w ^ d = w * w ^ m := by
                  dsimp [m]; rw [← pow_succ', Nat.sub_add_cancel hd_pos]
                have hcancel : ((‖w - z‖ ^ 2 : ℝ) : ℂ) * Q1.eval w = (xw : ℂ) * w ^ m := by
                  apply mul_left_cancel₀ hw_ne
                  calc w * (((‖w - z‖ ^ 2 : ℝ) : ℂ) * Q1.eval w)
                      = ((‖w - z‖ ^ 2 : ℝ) : ℂ) * w * Q1.eval w := by ring
                    _ = (xw : ℂ) * (w * w ^ m) := by rw [hmul_eq, hwd]
                    _ = w * ((xw : ℂ) * w ^ m) := by ring
                have hQ1_w : Q1.eval w = ((xw / ‖w - z‖ ^ 2 : ℝ) : ℂ) * w ^ m := by
                  rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff (by exact_mod_cast hnw.ne')]
                  rw [mul_comm, hcancel]
                rw [hQ1_w, mul_assoc, ← zpow_natCast w m, ← zpow_add₀ hw_ne, add_neg_cancel,
                  zpow_zero, mul_one]
              have hre_nonneg : 0 ≤ (Q1.eval z * z ^ (-(m : ℤ))).re := by
                have hre_t := (Complex.continuous_re.continuousAt.tendsto).comp hlim
                refine ge_of_tendsto hre_t ?_
                filter_upwards [hev] with ε ⟨y, hy0, hy⟩
                dsimp [Function.comp]; rw [hy, Complex.ofReal_re]; exact hy0
              have him_zero : (Q1.eval z * z ^ (-(m : ℤ))).im = 0 := by
                have him_t := (Complex.continuous_im.continuousAt.tendsto).comp hlim
                have h0 : Filter.Tendsto (fun _ : ℝ => (0 : ℝ))
                    (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds 0) :=
                  tendsto_const_nhds
                refine tendsto_nhds_unique him_t (h0.congr' ?_)
                filter_upwards [hev] with ε ⟨y, _, hy⟩
                dsimp [Function.comp]; rw [hy, Complex.ofReal_im]
              refine ⟨(Q1.eval z * z ^ (-(m : ℤ))).re, hre_nonneg, ?_⟩
              have hc : Q1.eval z * z ^ (-(m : ℤ)) =
                  ((Q1.eval z * z ^ (-(m : ℤ))).re : ℂ) :=
                Complex.ext rfl (by rw [him_zero, Complex.ofReal_im])
              change Q1.eval z = _ * z ^ m
              rw [← hc, mul_assoc, ← zpow_natCast z m, ← zpow_add₀ hα_ne, neg_add_cancel,
                zpow_zero, mul_one]
            · have hnz : 0 < ‖z - α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hza))
              refine ⟨x / ‖z - α‖ ^ 2, div_nonneg hx0 hnz.le, ?_⟩
              have hmul_eq : ((‖z - α‖ ^ 2 : ℝ) : ℂ) * z * Q1.eval z = (x : ℂ) * z ^ d := by
                rw [← hfac_eval z hz, ← Polynomial.eval_mul, ← hQ1, hx]
              have hzd : z ^ d = z * z ^ (d - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel hd_pos]
              have hcancel : ((‖z - α‖ ^ 2 : ℝ) : ℂ) * Q1.eval z = (x : ℂ) * z ^ (d - 1) := by
                apply mul_left_cancel₀ hz_ne
                calc z * (((‖z - α‖ ^ 2 : ℝ) : ℂ) * Q1.eval z)
                    = ((‖z - α‖ ^ 2 : ℝ) : ℂ) * z * Q1.eval z := by ring
                  _ = (x : ℂ) * (z * z ^ (d - 1)) := by rw [hmul_eq, hzd]
                  _ = z * ((x : ℂ) * z ^ (d - 1)) := by ring
              rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff (by exact_mod_cast hnz.ne')]
              rw [mul_comm, hcancel]
          obtain ⟨q1, hq1_deg, hq1_eq⟩ := ih (d - 1) (by omega) Q1 hQ1_deg hQ1_real
          refine ⟨(Polynomial.X - Polynomial.C α) * q1, ?_, fun z hz => ?_⟩
          · exact (Polynomial.natDegree_mul_le).trans (by
              rw [Polynomial.natDegree_X_sub_C]; omega)
          · rw [hQ1, Polynomial.eval_mul, hfac_eval z hz, hq1_eq z hz]
            simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
              norm_mul, mul_pow, Complex.ofReal_mul]
            have hzd : z ^ d = z * z ^ (d - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hd_pos]
            rw [hzd]; ring


open TruthMines.Results.KrzyzUniformBound

/-! ## Extremizer pole geometry, KKT self-reciprocal polynomial `R`, and stationary polynomial `S` -/

/-- The unit-circle Herglotz pole `ζ_j = exp(i θ_j) = conj (cfgAtom cfg j)`. -/
noncomputable def cfgPole (cfg : AtomicConfig) (j : Fin cfg.N) : ℂ :=
  Complex.exp (Complex.I * (cfg.angle j : ℂ))

lemma norm_cfgPole (cfg : AtomicConfig) (j : Fin cfg.N) : ‖cfgPole cfg j‖ = 1 := by
  unfold cfgPole
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma cfgPole_ne_zero (cfg : AtomicConfig) (j : Fin cfg.N) : cfgPole cfg j ≠ 0 :=
  Complex.exp_ne_zero _

lemma conj_cfgPole (cfg : AtomicConfig) (j : Fin cfg.N) :
    conj (cfgPole cfg j) = cfgAtom cfg j := by
  unfold cfgPole cfgAtom
  rw [← Complex.exp_conj]
  congr 1
  simp

lemma conj_cfgAtom (cfg : AtomicConfig) (j : Fin cfg.N) :
    conj (cfgAtom cfg j) = cfgPole cfg j := by
  rw [← conj_cfgPole, Complex.conj_conj]

lemma cfgAtom_mul_cfgPole (cfg : AtomicConfig) (j : Fin cfg.N) :
    cfgAtom cfg j * cfgPole cfg j = 1 := by
  rw [← conj_cfgPole, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_cfgPole]
  norm_num

lemma cfgPole_injective (cfg : AtomicConfig) : Function.Injective (cfgPole cfg) := by
  have hlt_ne : ∀ {i j : Fin cfg.N}, i < j → cfgPole cfg i ≠ cfgPole cfg j := by
    intro i j hij heq
    unfold cfgPole at heq
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨n, hn⟩ := heq
    have him : cfg.angle i = cfg.angle j + (n : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simp [mul_assoc] at this
      linarith
    have hpos : 0 < cfg.angle j - cfg.angle i := sub_pos.mpr (cfg.hangle_strict hij)
    have hspan : cfg.angle j - cfg.angle i < 2 * Real.pi := by
      have h0 : cfg.angle ⟨0, by have := cfg.hN; omega⟩ ≤ cfg.angle i :=
        cfg.hangle_strict.monotone (Nat.zero_le i.1)
      have hN : cfg.angle j ≤ cfg.angle ⟨cfg.N - 1, by have := cfg.hN; omega⟩ :=
        cfg.hangle_strict.monotone (by change j.1 ≤ cfg.N - 1; omega)
      linarith [cfg.hangle_span]
    have hn0 : n = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h2 : |cfg.angle j - cfg.angle i| = |(n : ℝ)| * (2 * Real.pi) := by
        rw [show cfg.angle j - cfg.angle i = -(n : ℝ) * (2 * Real.pi) by linarith,
          abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      rw [abs_of_pos hpos] at h2
      nlinarith [Real.two_le_pi]
    subst hn0; simp at him; linarith
  intro i j heq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (hlt_ne hlt heq).elim
  · rfl
  · exact (hlt_ne hgt heq.symm).elim

lemma cfgAtom_injective (cfg : AtomicConfig) : Function.Injective (cfgAtom cfg) := by
  intro i j heq
  apply cfgPole_injective cfg
  have := congrArg conj heq
  simpa [conj_cfgAtom] using this

private lemma poly_eq_of_eval_unit_circle {P Q : Polynomial ℂ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → P.eval z = Q.eval z) : P = Q := by
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hsub : {z : ℂ | ‖z‖ = 1} ⊆ ((P - Q).roots.toFinset : Set ℂ) := by
    intro z hz
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne,
      Polynomial.IsRoot.def, Polynomial.eval_sub, h z hz, sub_self]
  exact unit_circle_infinite ((P - Q).roots.toFinset.finite_toSet.subset hsub)

private lemma natDegree_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (d : ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ d) : (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

/-- Degree-`≤ 16` self-reciprocal KKT polynomial
`R(z) = ∑_{k=0}^8 c_k z^k + ∑_{k=0}^7 conj(c_k) z^{16 - k}` where `c_k = taylorCoeff (atomicInner cfg) k`. -/
noncomputable def polyR (cfg : AtomicConfig) : Polynomial ℂ :=
  (∑ k ∈ Finset.range 9, Polynomial.C (taylorCoeff (atomicInner cfg) k) * Polynomial.X ^ k) +
    (∑ k ∈ Finset.range 8,
      Polynomial.C (conj (taylorCoeff (atomicInner cfg) k)) * Polynomial.X ^ (16 - k))

lemma polyR_natDegree_le (cfg : AtomicConfig) : (polyR cfg).natDegree ≤ 16 := by
  unfold polyR
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_finset_sum_le _ _ 16 fun k hk => ?_
    have hk8 : k ≤ 8 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · refine natDegree_finset_sum_le _ _ 16 fun k hk => ?_
    have hk7 : k ≤ 7 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma polyR_coeff_le_eight (cfg : AtomicConfig) {k : ℕ} (hk : k ≤ 8) :
    (polyR cfg).coeff k = taylorCoeff (atomicInner cfg) k := by
  unfold polyR
  rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  have h1 : (∑ x ∈ Finset.range 9,
      (Polynomial.C (taylorCoeff (atomicInner cfg) x) * Polynomial.X ^ x).coeff k) =
      taylorCoeff (atomicInner cfg) k := by
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [Nat.lt_succ_of_le hk]
  have h2 : (∑ x ∈ Finset.range 8,
      (Polynomial.C (conj (taylorCoeff (atomicInner cfg) x)) * Polynomial.X ^ (16 - x)).coeff k) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx7 : x ≤ 7 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    have hne : k ≠ 16 - x := by omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  rw [h1, h2, add_zero]

private lemma sum_Icc_one_eight {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ k ∈ Finset.Icc (1 : ℕ) 8, f k =
      f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  have h : Finset.Icc (1 : ℕ) 8 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [h]
  simp [add_assoc]

private lemma sum_range_eight {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ k ∈ Finset.range 8, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp [Finset.sum_range_succ, add_assoc]

private lemma sum_range_nine {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ k ∈ Finset.range 9, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp [Finset.sum_range_succ, add_assoc]

private lemma two_re_eq_add_conj (w : ℂ) : ((2 * w).re : ℂ) = w + conj w := by
  apply Complex.ext
  · simp; ring
  · simp

lemma polyR_eval_unit_circle (cfg : AtomicConfig) {M₈ : ℝ}
    (htc8 : taylorCoeff (atomicInner cfg) 8 = (M₈ : ℂ))
    {z : ℂ} (hz : ‖z‖ = 1) :
    (polyR cfg).eval z = (((kktPoly (atomicInner cfg) (conj z)).re : ℝ) : ℂ) * z ^ 8 := by
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hz_inv : conj z = z⁻¹ := conj_eq_inv_of_norm_eq_one hz
  unfold polyR kktPoly
  rw [Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [htc8, Complex.add_re, Complex.ofReal_re, Complex.ofReal_add, two_re_eq_add_conj,
    map_sum, sum_range_nine, sum_range_eight, sum_Icc_one_eight, sum_Icc_one_eight]
  simp only [htc8, map_mul, map_pow, map_inv₀, hz_inv, inv_inv]
  field_simp [hz_ne]
  ring

/-- Stationary polynomial `S(z) = ∑_{k=1}^7 k c_k z^k + 8 c_8 z^8 + ∑_{k=1}^7 k conj(c_k) z^{16 - k}`. -/
noncomputable def polyS (cfg : AtomicConfig) : Polynomial ℂ :=
  (∑ k ∈ Finset.range 9, Polynomial.C ((k : ℂ) * taylorCoeff (atomicInner cfg) k) * Polynomial.X ^ k) +
    (∑ k ∈ Finset.range 8,
      Polynomial.C ((k : ℂ) * conj (taylorCoeff (atomicInner cfg) k)) * Polynomial.X ^ (16 - k))

/-- Outward radial derivative `D_h(w) = Re(2 ∑_{k=1}^8 k c_{8-k} w^k)` of the harmonic extension of `h`. -/
noncomputable def kktRadialDeriv (g : ℂ → ℂ) (w : ℂ) : ℝ :=
  (2 * ∑ k ∈ Finset.Icc (1 : ℕ) 8, (k : ℂ) * taylorCoeff g (8 - k) * w ^ k).re

lemma polyS_eval_unit_circle (cfg : AtomicConfig) {M₈ : ℝ}
    (htc8 : taylorCoeff (atomicInner cfg) 8 = (M₈ : ℂ))
    {z : ℂ} (hz : ‖z‖ = 1) :
    (polyS cfg).eval z =
      (((8 * (kktPoly (atomicInner cfg) (conj z)).re -
          kktRadialDeriv (atomicInner cfg) (conj z) : ℝ)) : ℂ) * z ^ 8 := by
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hz_inv : conj z = z⁻¹ := conj_eq_inv_of_norm_eq_one hz
  have hR := polyR_eval_unit_circle cfg htc8 hz
  rw [Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, mul_assoc, ← hR]
  unfold polyR polyS kktRadialDeriv
  rw [Polynomial.eval_add, Polynomial.eval_add,
    Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
    Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
    two_re_eq_add_conj, map_sum,
    sum_range_nine, sum_range_eight, sum_range_nine, sum_range_eight,
    sum_Icc_one_eight, sum_Icc_one_eight]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_natCast, htc8, map_mul, map_natCast, map_pow, map_inv₀, hz_inv, inv_inv]
  push_cast
  field_simp [hz_ne]
  ring

/-! ## Proof of the polynomial stationary identity `B(X)^2 * S(X) = A(X) * R(X)` -/

/-- Monic pole polynomial `B(X) = ∏_{j : Fin cfg.N} (X - C ζ_j)`. -/
noncomputable def polyB (cfg : AtomicConfig) : Polynomial ℂ :=
  ∏ j : Fin cfg.N, (Polynomial.X - Polynomial.C (cfgPole cfg j))

/-- Numerator `A(X)` of `(-z p'(z)) B(z)^2 = -∑_j 2 m_j ζ_j X ∏_{m ≠ j} (X - C ζ_m)^2`. -/
noncomputable def polyA (cfg : AtomicConfig) : Polynomial ℂ :=
  -∑ j : Fin cfg.N,
    Polynomial.C (2 * (cfg.mass j : ℂ) * cfgPole cfg j) * Polynomial.X *
      ∏ m ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (cfgPole cfg m)) ^ 2

lemma polyB_eval_zero_ne_zero (cfg : AtomicConfig) : (polyB cfg).eval 0 ≠ 0 := by
  unfold polyB
  rw [Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  simp [cfgPole_ne_zero cfg j]

lemma norm_polyB_eval_zero (cfg : AtomicConfig) : ‖(polyB cfg).eval 0‖ = 1 := by
  unfold polyB
  rw [Polynomial.eval_prod, norm_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  simp [norm_cfgPole]

lemma polyB_natDegree (cfg : AtomicConfig) : (polyB cfg).natDegree = cfg.N := by
  unfold polyB
  have hne : ∀ j ∈ (Finset.univ : Finset (Fin cfg.N)),
      Polynomial.X - Polynomial.C (cfgPole cfg j) ≠ 0 :=
    fun j _ => Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.natDegree_prod _ _ hne]
  simp

lemma polyA_natDegree_le (cfg : AtomicConfig) : (polyA cfg).natDegree ≤ 2 * cfg.N - 1 := by
  unfold polyA
  rw [Polynomial.natDegree_neg]
  refine natDegree_finset_sum_le _ _ (2 * cfg.N - 1) fun j _ => ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : (Polynomial.C (2 * (cfg.mass j : ℂ) * cfgPole cfg j) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have h2 : (∏ m ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (cfgPole cfg m)) ^ 2).natDegree ≤
      2 * (cfg.N - 1) := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hle : ∀ m ∈ Finset.univ.erase j,
        ((Polynomial.X - Polynomial.C (cfgPole cfg m)) ^ 2).natDegree ≤ 2 := by
      intro m _
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
    refine (Finset.sum_le_sum hle).trans ?_
    simp [Finset.card_erase_of_mem (Finset.mem_univ j), mul_comm]
  have hN := cfg.hN
  omega

lemma polyA_eval_zero (cfg : AtomicConfig) : (polyA cfg).eval 0 = 0 := by
  unfold polyA
  rw [Polynomial.eval_neg, Polynomial.eval_finsetSum]
  simp

private lemma prod_sq_dvd_of_pointwise {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (ζ : ι → ℂ) (hinj : Function.Injective ζ)
    (R : Polynomial ℂ) (hdvd : ∀ i ∈ s, (Polynomial.X - Polynomial.C (ζ i)) ^ 2 ∣ R) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (ζ i)) ^ 2) ∣ R := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨U, hU⟩ := ih (fun i hi => hdvd i (Finset.mem_insert_of_mem hi))
    obtain ⟨V, hV⟩ := hdvd a (Finset.mem_insert_self a s)
    have hprod_ne : (∏ i ∈ s, (Polynomial.X - Polynomial.C (ζ i)) ^ 2).eval (ζ a) ≠ 0 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      refine pow_ne_zero 2 (sub_ne_zero.mpr fun heq => ha ?_)
      exact hinj heq ▸ hi
    have hU_root : U.eval (ζ a) = 0 := by
      have hev := congrArg (Polynomial.eval (ζ a)) hU
      have hev2 := congrArg (Polynomial.eval (ζ a)) hV
      rw [hev2] at hev
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow (by decide : 2 ≠ 0),
        zero_mul] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_left hprod_ne
    obtain ⟨U1, hU1⟩ := Polynomial.dvd_iff_isRoot.mpr hU_root
    have hcancel1 : (∏ i ∈ s, (Polynomial.X - Polynomial.C (ζ i)) ^ 2) * U1 =
        (Polynomial.X - Polynomial.C (ζ a)) * V := by
      apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (ζ a))
      calc (Polynomial.X - Polynomial.C (ζ a)) *
            ((∏ i ∈ s, (Polynomial.X - Polynomial.C (ζ i)) ^ 2) * U1)
          = (∏ i ∈ s, (Polynomial.X - Polynomial.C (ζ i)) ^ 2) *
              ((Polynomial.X - Polynomial.C (ζ a)) * U1) := by ring
        _ = R := by rw [← hU1, ← hU]
        _ = (Polynomial.X - Polynomial.C (ζ a)) * ((Polynomial.X - Polynomial.C (ζ a)) * V) := by
              rw [hV]; ring
    have hU1_root : U1.eval (ζ a) = 0 := by
      have hev := congrArg (Polynomial.eval (ζ a)) hcancel1
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_self, zero_mul] at hev
      exact (mul_eq_zero.mp hev).resolve_left hprod_ne
    obtain ⟨U2, hU2⟩ := Polynomial.dvd_iff_isRoot.mpr hU1_root
    refine ⟨U2, ?_⟩
    rw [hU, hU1, hU2]
    ring

private lemma taylorCoeff_pow_mul :
    ∀ (m : ℕ) {H : ℂ → ℂ}, DifferentiableOn ℂ H (Metric.ball 0 1) →
      ∀ k : ℕ, taylorCoeff (fun w => w ^ m * H w) k =
        if m ≤ k then taylorCoeff H (k - m) else 0
  | 0, H, _, k => by simp
  | m + 1, H, hH, 0 => by
    have he : (fun w : ℂ => w ^ (m + 1) * H w) = fun w => w * (w ^ m * H w) := by
      funext w; rw [pow_succ']; ring
    rw [he, taylorCoeff_mul_id_zero]
    simp
  | m + 1, H, hH, k + 1 => by
    have hmH : DifferentiableOn ℂ (fun w => w ^ m * H w) (Metric.ball 0 1) :=
      (differentiableOn_id.pow m).mul hH
    have he : (fun w : ℂ => w ^ (m + 1) * H w) = fun w => w * (w ^ m * H w) := by
      funext w; rw [pow_succ']; ring
    rw [he, taylorCoeff_mul_id hmH k, taylorCoeff_pow_mul m hH k]
    by_cases hmk : m ≤ k
    · have h1 : m + 1 ≤ k + 1 := Nat.succ_le_succ hmk
      simp [hmk, h1, Nat.succ_sub_succ]
    · have h1 : ¬ (m + 1 ≤ k + 1) := by omega
      simp [hmk, h1]

private lemma taylorCoeff_poly_eval_mul (P : Polynomial ℂ) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (Metric.ball 0 1)) (k : ℕ) :
    taylorCoeff (fun w => P.eval w * H w) k =
      ∑ m ∈ Finset.range (k + 1), P.coeff m * taylorCoeff H (k - m) := by
  let d := max P.natDegree k
  have hdP : P.natDegree < d + 1 := Nat.lt_succ_of_le (le_max_left _ _)
  have hfun : (fun w : ℂ => P.eval w * H w) =
      fun w => ∑ m ∈ Finset.range (d + 1), P.coeff m * (w ^ m * H w) := by
    funext w
    rw [Polynomial.eval_eq_sum_range' hdP, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hfun, taylorCoeff_finset_sum_of_ball _ zero_lt_one]
  · have hsum :
        (∑ m ∈ Finset.range (d + 1), taylorCoeff (fun w => P.coeff m * (w ^ m * H w)) k) =
          ∑ m ∈ Finset.range (d + 1),
            if m ≤ k then P.coeff m * taylorCoeff H (k - m) else 0 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      have hmH : DifferentiableOn ℂ (fun w => w ^ m * H w) (Metric.ball 0 1) :=
        (differentiableOn_id.pow m).mul hH
      rw [taylorCoeff_const_mul_of_ball _ zero_lt_one hmH, taylorCoeff_pow_mul m hH k]
      split_ifs <;> ring
    rw [hsum]
    have hlhs : (∑ m ∈ Finset.range (k + 1), P.coeff m * taylorCoeff H (k - m)) =
        ∑ m ∈ Finset.range (k + 1),
          if m ≤ k then P.coeff m * taylorCoeff H (k - m) else 0 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      simp [hmk]
    rw [hlhs]
    have hkd : k + 1 ≤ d + 1 := Nat.succ_le_succ (le_max_right _ _)
    symm
    refine Finset.sum_subset (Finset.range_mono hkd) ?_
    intro m _ hnot
    have hgt : ¬ m ≤ k := by
      rw [Finset.mem_range] at hnot; omega
    simp [hgt]
  · intro m _
    exact (differentiableOn_const _).mul ((differentiableOn_id.pow m).mul hH)

private lemma hasDerivAt_atomicInner_ball (cfg : AtomicConfig)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (atomicInner cfg)
      ((-(∑ j : Fin cfg.N,
          (cfg.mass j : ℂ) * (2 * cfgPole cfg j / (cfgPole cfg j - z) ^ 2))) *
        atomicInner cfg z) z := by
  have hp : HasDerivAt (atomicHerglotz cfg)
      (∑ j : Fin cfg.N, (cfg.mass j : ℂ) * (2 * cfgPole cfg j / (cfgPole cfg j - z) ^ 2)) z := by
    unfold atomicHerglotz
    have hterm : ∀ j : Fin cfg.N,
        HasDerivAt (fun w => (cfg.mass j : ℂ) * ((cfgPole cfg j + w) / (cfgPole cfg j - w)))
          ((cfg.mass j : ℂ) * (2 * cfgPole cfg j / (cfgPole cfg j - z) ^ 2)) z := by
      intro j
      have hden_ne : cfgPole cfg j - z ≠ 0 := by
        intro h0
        have heq : z = cfgPole cfg j := (sub_eq_zero.mp h0).symm
        rw [Metric.mem_ball, dist_zero_right, heq, norm_cfgPole] at hz
        exact lt_irrefl 1 hz
      have hnum : HasDerivAt (fun w => cfgPole cfg j + w) 1 z :=
        (hasDerivAt_id z).const_add (cfgPole cfg j)
      have hden : HasDerivAt (fun w => cfgPole cfg j - w) (-1) z := by
        have h01 := (hasDerivAt_const z (cfgPole cfg j)).fun_sub (hasDerivAt_id z)
        simpa using h01
      have hq := (hnum.div hden hden_ne).const_mul (cfg.mass j : ℂ)
      refine hq.congr_deriv ?_
      congr 1; ring
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)
    exact hsum
  have hneg : HasDerivAt (fun w => -atomicHerglotz cfg w)
      (-(∑ j : Fin cfg.N, (cfg.mass j : ℂ) * (2 * cfgPole cfg j / (cfgPole cfg j - z) ^ 2))) z :=
    hp.fun_neg
  unfold atomicInner
  exact hneg.cexp.congr_deriv (by ring)

private lemma polyB_sq_mul_deriv_atomicInner_ball (cfg : AtomicConfig)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ((polyB cfg ^ 2).eval z) * (z * deriv (atomicInner cfg) z) =
      (polyA cfg).eval z * atomicInner cfg z := by
  have hd := (hasDerivAt_atomicInner_ball cfg hz).deriv
  rw [hd]
  unfold polyA polyB
  rw [Polynomial.eval_pow, Polynomial.eval_prod, Polynomial.eval_neg, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub]
  have hprod_split : ∀ j : Fin cfg.N,
      (∏ i : Fin cfg.N, (z - cfgPole cfg i)) ^ 2 =
        (cfgPole cfg j - z) ^ 2 * ∏ m ∈ Finset.univ.erase j, (z - cfgPole cfg m) ^ 2 := by
    intro j
    rw [← Finset.mul_prod_erase Finset.univ (fun i => z - cfgPole cfg i) (Finset.mem_univ j),
      mul_pow, Finset.prod_pow]
    congr 1; ring
  have hden_ne : ∀ j : Fin cfg.N, (cfgPole cfg j - z) ^ 2 ≠ 0 := by
    intro j
    refine pow_ne_zero 2 (sub_ne_zero.mpr fun h0 => ?_)
    have heq : z = cfgPole cfg j := h0.symm
    rw [Metric.mem_ball, dist_zero_right, heq, norm_cfgPole] at hz
    exact lt_irrefl 1 hz
  have hsum_eq :
      ((∏ i : Fin cfg.N, (z - cfgPole cfg i)) ^ 2) *
          (z * (-(∑ j : Fin cfg.N,
            (cfg.mass j : ℂ) * (2 * cfgPole cfg j / (cfgPole cfg j - z) ^ 2)))) =
        -(∑ j : Fin cfg.N,
            2 * (cfg.mass j : ℂ) * cfgPole cfg j * z *
              ∏ m ∈ Finset.univ.erase j, (z - cfgPole cfg m) ^ 2) := by
    rw [mul_neg, mul_neg, ← mul_assoc, mul_comm _ z, mul_assoc, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, mul_comm z _, hprod_split j]
    have hc := hden_ne j
    have hc1 : cfgPole cfg j - z ≠ 0 := fun h0 => hc (by rw [h0]; norm_num)
    field_simp [hc1]
  calc
    (∏ i : Fin cfg.N, (z - cfgPole cfg i)) ^ 2 *
        (z * (-(∑ j : Fin cfg.N, (cfg.mass j : ℂ) * (2 * cfgPole cfg j / (cfgPole cfg j - z) ^ 2)) *
          atomicInner cfg z))
        = (((∏ i : Fin cfg.N, (z - cfgPole cfg i)) ^ 2) *
            (z * (-(∑ j : Fin cfg.N,
              (cfg.mass j : ℂ) * (2 * cfgPole cfg j / (cfgPole cfg j - z) ^ 2))))) *
            atomicInner cfg z := by ring
    _ = -(∑ j : Fin cfg.N,
            2 * (cfg.mass j : ℂ) * cfgPole cfg j * z *
              ∏ m ∈ Finset.univ.erase j, (z - cfgPole cfg m) ^ 2) *
          atomicInner cfg z := by rw [hsum_eq]

private lemma X_pow_dvd_cancel_of_eval_zero_ne {G : Polynomial ℂ} (hG0 : G.eval 0 ≠ 0) :
    ∀ (m : ℕ) (P : Polynomial ℂ), Polynomial.X ^ m ∣ G * P → Polynomial.X ^ m ∣ P
  | 0, P, _ => by simp
  | m + 1, P, hdvd => by
    have hdvd_m : Polynomial.X ^ m ∣ G * P :=
      dvd_trans ⟨Polynomial.X, by rw [pow_succ]⟩ hdvd
    obtain ⟨P1, hP1⟩ := X_pow_dvd_cancel_of_eval_zero_ne hG0 m P hdvd_m
    obtain ⟨Q, hQ⟩ := hdvd
    have hcancel : G * P1 = Polynomial.X * Q := by
      apply mul_left_cancel₀ (pow_ne_zero m Polynomial.X_ne_zero)
      calc Polynomial.X ^ m * (G * P1)
          = G * (Polynomial.X ^ m * P1) := by ring
        _ = G * P := by rw [← hP1]
        _ = Polynomial.X ^ (m + 1) * Q := hQ
        _ = Polynomial.X ^ m * (Polynomial.X * Q) := by rw [pow_succ]; ring
    have hP1_0 : P1.eval 0 = 0 := by
      have hev := congrArg (Polynomial.eval 0) hcancel
      simp only [Polynomial.eval_mul, Polynomial.eval_X, zero_mul] at hev
      exact (mul_eq_zero.mp hev).resolve_left hG0
    have hX_P1 : Polynomial.X ∣ P1 := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      exact hP1_0
    obtain ⟨P2, hP2⟩ := hX_P1
    exact ⟨P2, by rw [hP1, hP2, pow_succ]; ring⟩

private lemma polyA_eval_exp_eq_slope_mul_polyB_sq (cfg : AtomicConfig) (θ : ℝ)
    (hsin : ∀ j : Fin cfg.N, Real.sin ((θ - cfg.angle j) / 2) ≠ 0) :
    (polyA cfg).eval (Complex.exp (Complex.I * (θ : ℂ))) =
      ((atomicSlope cfg θ : ℝ) : ℂ) * ((polyB cfg).eval (Complex.exp (Complex.I * (θ : ℂ)))) ^ 2 := by
  let z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  unfold polyA polyB atomicSlope
  rw [Polynomial.eval_neg, Polynomial.eval_finsetSum, Polynomial.eval_prod,
    Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub]
  have hprod_split :
      (∏ i : Fin cfg.N, (z - cfgPole cfg i)) ^ 2 =
        (z - cfgPole cfg j) ^ 2 * ∏ m ∈ Finset.univ.erase j, (z - cfgPole cfg m) ^ 2 := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => z - cfgPole cfg i) (Finset.mem_univ j),
      mul_pow, Finset.prod_pow]
  rw [hprod_split]
  let δ : ℝ := (θ - cfg.angle j) / 2
  let u : ℂ := Complex.exp (Complex.I * (((θ + cfg.angle j) / 2 : ℝ) : ℂ))
  have hz_eq : z = u * Complex.exp ((δ : ℂ) * Complex.I) := by
    dsimp [z, u, δ]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hζ_eq : cfgPole cfg j = u * Complex.exp ((-δ : ℝ) * Complex.I) := by
    dsimp [cfgPole, u, δ]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hdiff : z - cfgPole cfg j = u * (2 * Complex.I * (Real.sin δ : ℂ)) := by
    rw [hz_eq, hζ_eq, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    have hsc : Complex.sin (δ : ℂ) = (Real.sin δ : ℂ) := (Complex.ofReal_sin δ).symm
    rw [hsc]
    ring
  have hprod_uz : cfgPole cfg j * z = u ^ 2 := by
    rw [hz_eq, hζ_eq]
    calc u * Complex.exp ((-δ : ℝ) * Complex.I) * (u * Complex.exp ((δ : ℂ) * Complex.I))
        = u ^ 2 * (Complex.exp ((-δ : ℝ) * Complex.I) * Complex.exp ((δ : ℂ) * Complex.I)) := by ring
      _ = u ^ 2 * Complex.exp (0 : ℂ) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
      _ = u ^ 2 := by rw [Complex.exp_zero, mul_one]
  have hsin_c : (Real.sin δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hsin j)
  have hkey : -(2 * (cfg.mass j : ℂ) * cfgPole cfg j * z) =
      ((cfg.mass j / (2 * (Real.sin δ) ^ 2) : ℝ) : ℂ) * (z - cfgPole cfg j) ^ 2 := by
    rw [show -(2 * (cfg.mass j : ℂ) * cfgPole cfg j * z) =
        -(2 * (cfg.mass j : ℂ) * (cfgPole cfg j * z)) by ring,
      hprod_uz, hdiff, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_pow]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [hsin_c]
    rw [hI2]
    ring
  calc
    -(2 * (cfg.mass j : ℂ) * cfgPole cfg j * z *
        ∏ m ∈ Finset.univ.erase j, (z - cfgPole cfg m) ^ 2)
        = -(2 * (cfg.mass j : ℂ) * cfgPole cfg j * z) *
            ∏ m ∈ Finset.univ.erase j, (z - cfgPole cfg m) ^ 2 := by ring
    _ = ((cfg.mass j / (2 * (Real.sin δ) ^ 2) : ℝ) : ℂ) *
          ((z - cfgPole cfg j) ^ 2 * ∏ m ∈ Finset.univ.erase j, (z - cfgPole cfg m) ^ 2) := by
          rw [hkey, mul_assoc]

/-- **Exact Polynomial Stationary Phase Identity**:
for any extremal `AtomicConfig` `cfg` (`cfg.N ≤ 8`), `(polyB cfg)^2 * polyS cfg = polyA cfg * polyR cfg`. -/
theorem stationary_poly_identity
    (cfg : AtomicConfig) (_hN_le8 : cfg.N ≤ 8) {M₈ : ℝ}
    (htc8 : taylorCoeff (atomicInner cfg) 8 = (M₈ : ℂ))
    (hkkt_nonneg : ∀ w : ℂ, ‖w‖ = 1 → 0 ≤ (kktPoly (atomicInner cfg) w).re)
    (hkkt_zero : ∀ j : Fin cfg.N, (kktPoly (atomicInner cfg) (cfgAtom cfg j)).re = 0) :
    (polyB cfg) ^ 2 * polyS cfg = polyA cfg * polyR cfg := by
  have hR_real : ∀ z : ℂ, ‖z‖ = 1 → ∃ x : ℝ, 0 ≤ x ∧ (polyR cfg).eval z = (x : ℂ) * z ^ 8 := by
    intro z hz
    refine ⟨(kktPoly (atomicInner cfg) (conj z)).re, ?_, polyR_eval_unit_circle cfg htc8 hz⟩
    exact hkkt_nonneg (conj z) (by simpa using hz)
  have hdouble : ∀ j : Fin cfg.N, (Polynomial.X - Polynomial.C (cfgPole cfg j)) ^ 2 ∣ polyR cfg := by
    intro j
    refine unit_circle_double_root_of_nonneg 8 (polyR cfg) hR_real (norm_cfgPole cfg j) ?_
    rw [polyR_eval_unit_circle cfg htc8 (norm_cfgPole cfg j), conj_cfgPole, hkkt_zero j]
    simp
  have hB2_dvd : (polyB cfg) ^ 2 ∣ polyR cfg := by
    have h1 : (polyB cfg) ^ 2 =
        ∏ j ∈ (Finset.univ : Finset (Fin cfg.N)), (Polynomial.X - Polynomial.C (cfgPole cfg j)) ^ 2 := by
      unfold polyB; rw [Finset.prod_pow]
    rw [h1]
    exact prod_sq_dvd_of_pointwise Finset.univ (cfgPole cfg) (cfgPole_injective cfg)
      (polyR cfg) (fun j _ => hdouble j)
  obtain ⟨W, hW⟩ := hB2_dvd
  let S_cand : Polynomial ℂ := polyA cfg * W
  suffices hS_eq : S_cand = polyS cfg by
    rw [← hS_eq]
    dsimp [S_cand]
    rw [hW]
    ring
  have hS_deg16 : S_cand.natDegree ≤ 16 := by
    by_cases hW0 : W = 0
    · simp [S_cand, hW0]
    · have hB_ne : (polyB cfg) ^ 2 ≠ 0 := by
        intro h0
        have := congrArg (Polynomial.eval 0) h0
        simp [polyB_eval_zero_ne_zero cfg] at this
      have hW_deg : 2 * cfg.N + W.natDegree ≤ 16 := by
        have h1 : (polyR cfg).natDegree = ((polyB cfg) ^ 2).natDegree + W.natDegree := by
          rw [hW, Polynomial.natDegree_mul hB_ne hW0]
        have h2 : ((polyB cfg) ^ 2).natDegree = 2 * cfg.N := by
          rw [Polynomial.natDegree_pow, polyB_natDegree]
        have h3 := polyR_natDegree_le cfg
        omega
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hA_deg := polyA_natDegree_le cfg
      have hN1 := cfg.hN
      omega
  have hS_le8 : ∀ k : ℕ, k ≤ 8 → S_cand.coeff k = (k : ℂ) * taylorCoeff (atomicInner cfg) k := by
    let D8 : Polynomial ℂ :=
      ∑ k ∈ Finset.range 9, Polynomial.C ((k : ℂ) * taylorCoeff (atomicInner cfg) k) * Polynomial.X ^ k
    have hD8_coeff : ∀ k ≤ 8, D8.coeff k = (k : ℂ) * taylorCoeff (atomicInner cfg) k := by
      intro k hk
      dsimp [D8]
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp [Nat.lt_succ_of_le hk]
    have hf_diff : DifferentiableOn ℂ (atomicInner cfg) (Metric.ball 0 1) := by
      intro z hz
      exact (hasDerivAt_atomicInner_ball cfg hz).differentiableAt.differentiableWithinAt
    have hzf'_diff : DifferentiableOn ℂ (fun z => z * deriv (atomicInner cfg) z) (Metric.ball 0 1) := by
      have hheq : Set.EqOn (fun z => z * deriv (atomicInner cfg) z)
          (fun z => z * ((-(∑ j : Fin cfg.N,
              (cfg.mass j : ℂ) * (2 * cfgPole cfg j / (cfgPole cfg j - z) ^ 2))) *
            atomicInner cfg z)) (Metric.ball 0 1) := by
        intro z hz
        dsimp only
        rw [(hasDerivAt_atomicInner_ball cfg hz).deriv]
      refine DifferentiableOn.congr ?_ hheq
      refine differentiableOn_id.mul (DifferentiableOn.mul ?_ hf_diff)
      refine DifferentiableOn.neg (DifferentiableOn.fun_sum fun j _ => ?_)
      refine (differentiableOn_const _).mul ((differentiableOn_const _).div ?_ ?_)
      · exact ((differentiableOn_const _).sub differentiableOn_id).pow 2
      · intro z hz
        refine pow_ne_zero 2 (sub_ne_zero.mpr fun h0 => ?_)
        have heq : z = cfgPole cfg j := h0.symm
        rw [Metric.mem_ball, dist_zero_right, heq, norm_cfgPole] at hz
        exact lt_irrefl 1 hz
    have hzf'_tc : ∀ k : ℕ, taylorCoeff (fun z => z * deriv (atomicInner cfg) z) k =
        (k : ℂ) * taylorCoeff (atomicInner cfg) k := by
      intro k
      rcases k with _ | k
      · rw [taylorCoeff_mul_id_zero]; simp
      · have hdf : DifferentiableOn ℂ (deriv (atomicInner cfg)) (Metric.ball 0 1) :=
          hf_diff.deriv Metric.isOpen_ball
        rw [taylorCoeff_mul_id hdf k, taylorCoeff_deriv]
    have hmod : ∀ k ≤ 8, ((polyB cfg) ^ 2 * (S_cand - D8)).coeff k = 0 := by
      intro k hk
      rw [mul_sub, Polynomial.coeff_sub]
      have hBS : (polyB cfg) ^ 2 * S_cand = polyA cfg * polyR cfg := by
        dsimp [S_cand]; rw [hW]; ring
      rw [hBS]
      have hAR : (polyA cfg * polyR cfg).coeff k =
          taylorCoeff (fun w => (polyA cfg).eval w * atomicInner cfg w) k := by
        rw [taylorCoeff_poly_eval_mul (polyA cfg) hf_diff k, Polynomial.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hkm : k - m ≤ 8 := by omega
        rw [polyR_coeff_le_eight cfg hkm]
      have hBD : ((polyB cfg) ^ 2 * D8).coeff k =
          taylorCoeff (fun w => ((polyB cfg) ^ 2).eval w * (w * deriv (atomicInner cfg) w)) k := by
        rw [taylorCoeff_poly_eval_mul ((polyB cfg) ^ 2) hzf'_diff k, Polynomial.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hkm : k - m ≤ 8 := by omega
        rw [hD8_coeff (k - m) hkm, hzf'_tc (k - m)]
      rw [hAR, hBD]
      have heq_ball : Set.EqOn
          (fun w => ((polyB cfg) ^ 2).eval w * (w * deriv (atomicInner cfg) w))
          (fun w => (polyA cfg).eval w * atomicInner cfg w) (Metric.ball 0 1) :=
        fun w hw => polyB_sq_mul_deriv_atomicInner_ball cfg hw
      rw [taylorCoeff_eq_of_eqOn_ball heq_ball k, sub_self]
    have hX9_prod : Polynomial.X ^ 9 ∣ (polyB cfg) ^ 2 * (S_cand - D8) := by
      rw [Polynomial.X_pow_dvd_iff]
      intro k hk
      exact hmod k (by omega)
    have hB2_0 : ((polyB cfg) ^ 2).eval 0 ≠ 0 := by
      rw [Polynomial.eval_pow]
      exact pow_ne_zero 2 (polyB_eval_zero_ne_zero cfg)
    have hX9_diff : Polynomial.X ^ 9 ∣ (S_cand - D8) :=
      X_pow_dvd_cancel_of_eval_zero_ne hB2_0 9 (S_cand - D8) hX9_prod
    rw [Polynomial.X_pow_dvd_iff] at hX9_diff
    intro k hk
    have h0 := hX9_diff k (by omega)
    rw [Polynomial.coeff_sub] at h0
    rw [sub_eq_zero.mp h0, hD8_coeff k hk]
  have hS_real : ∀ z : ℂ, ‖z‖ = 1 → ∃ x : ℝ, 0 ≤ x ∧ S_cand.eval z = (x : ℂ) * z ^ 8 := by
    intro z hz
    obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : ℝ, Complex.exp (Complex.I * (θ₀ : ℂ)) = z :=
      ⟨Complex.arg z, by simpa [hz, mul_comm] using Complex.norm_mul_exp_arg_mul_I z⟩
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
    have hlim : Filter.Tendsto
        (fun ε : ℝ => S_cand.eval (Complex.exp (Complex.I * ((θ₀ + ε : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * ((θ₀ + ε : ℝ) : ℂ))) ^ (-(8 : ℤ)))
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
        (nhds (S_cand.eval z * z ^ (-(8 : ℤ)))) := by
      have hg : Continuous (fun ε : ℝ => Complex.exp (Complex.I * ((θ₀ + ε : ℝ) : ℂ))) := by
        have hc : Continuous (fun ε : ℝ => Complex.I * ((θ₀ + ε : ℝ) : ℂ)) :=
          continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.add continuous_id))
        exact hc.cexp
      have hg0 : Complex.exp (Complex.I * ((θ₀ + (0 : ℝ) : ℝ) : ℂ)) = z := by
        simpa using hθ₀
      have h1 : Filter.Tendsto (fun ε : ℝ => S_cand.eval (Complex.exp (Complex.I * ((θ₀ + ε : ℝ) : ℂ))))
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (S_cand.eval z)) := by
        have := (S_cand.continuous.comp hg).continuousAt (x := (0 : ℝ)) |>.tendsto
        rw [Function.comp_apply, hg0] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h2 : Filter.Tendsto (fun ε : ℝ => (Complex.exp (Complex.I * ((θ₀ + ε : ℝ) : ℂ))) ^ (-(8 : ℤ)))
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (z ^ (-(8 : ℤ)))) := by
        have hc : ContinuousAt (fun w : ℂ => w ^ (-(8 : ℤ)))
            (Complex.exp (Complex.I * ((θ₀ + (0 : ℝ) : ℝ) : ℂ))) := by
          rw [hg0]; exact continuousAt_zpow₀ z _ (Or.inl hz_ne)
        have := (hc.comp (f := fun ε : ℝ => Complex.exp (Complex.I * ((θ₀ + ε : ℝ) : ℂ))) hg.continuousAt).tendsto
        rw [Function.comp_apply, hg0] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact h1.mul h2
    have hev_sin : ∀ j : Fin cfg.N,
        ∀ᶠ (ε : ℝ) in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
          Real.sin ((θ₀ + ε - cfg.angle j) / 2) ≠ 0 := by
      intro j
      by_cases h0 : Real.sin ((θ₀ - cfg.angle j) / 2) = 0
      · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi)] with ε hε hsin0
        rcases Set.mem_Ioo.mp hε with ⟨hε0, hε_pi⟩
        rw [Real.sin_eq_zero_iff] at h0 hsin0
        obtain ⟨m1, hm1⟩ := h0
        obtain ⟨m2, hm2⟩ := hsin0
        have hdiff_m : ε / 2 = ((m2 - m1 : ℤ) : ℝ) * Real.pi := by
          push_cast; linarith
        have hm_eq : m2 - m1 = 0 := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ |((m2 - m1 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          have h2 : |ε / 2| = |((m2 - m1 : ℤ) : ℝ)| * Real.pi := by
            rw [hdiff_m, abs_mul, abs_of_pos Real.pi_pos]
          rw [abs_of_pos (by linarith)] at h2
          nlinarith [Real.pi_pos]
        rw [hm_eq] at hdiff_m; simp at hdiff_m; linarith
      · have hcont : ContinuousAt (fun ε : ℝ => Real.sin ((θ₀ + ε - cfg.angle j) / 2)) 0 := by
          fun_prop
        have hopen := hcont.eventually_ne (by simpa using h0)
        exact hopen.filter_mono nhdsWithin_le_nhds
    have hev_all : ∀ᶠ (ε : ℝ) in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
        ∀ j : Fin cfg.N, Real.sin ((θ₀ + ε - cfg.angle j) / 2) ≠ 0 :=
      Filter.eventually_all.mpr hev_sin
    have hev : ∀ᶠ (ε : ℝ) in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
        ∃ y : ℝ, 0 ≤ y ∧
          S_cand.eval (Complex.exp (Complex.I * ((θ₀ + ε : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((θ₀ + ε : ℝ) : ℂ))) ^ (-(8 : ℤ)) = (y : ℂ) := by
      filter_upwards [hev_all] with ε hsin
      let w : ℂ := Complex.exp (Complex.I * ((θ₀ + ε : ℝ) : ℂ))
      have hw_norm : ‖w‖ = 1 := by
        dsimp [w]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
      have hBw_ne : ((polyB cfg).eval w) ^ 2 ≠ 0 := by
        unfold polyB
        rw [Polynomial.eval_prod]
        refine pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        intro hsub0
        have heqw : w = cfgPole cfg j := sub_eq_zero.mp hsub0
        dsimp [w, cfgPole] at heqw
        rw [Complex.exp_eq_exp_iff_exists_int] at heqw
        obtain ⟨m, hm⟩ := heqw
        have him : θ₀ + ε = cfg.angle j + (m : ℝ) * (2 * Real.pi) := by
          have := congrArg Complex.im hm
          simp [mul_assoc] at this; linarith
        apply hsin j
        rw [show (θ₀ + ε - cfg.angle j) / 2 = (m : ℝ) * Real.pi by linarith]
        exact Real.sin_int_mul_pi m
      have hAw := polyA_eval_exp_eq_slope_mul_polyB_sq cfg (θ₀ + ε) hsin
      have hBS_w : ((polyB cfg).eval w) ^ 2 * S_cand.eval w =
          (polyA cfg).eval w * (polyR cfg).eval w := by
        dsimp [S_cand]; rw [hW, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow]; ring
      rw [hAw, polyR_eval_unit_circle cfg htc8 hw_norm] at hBS_w
      have hSw : S_cand.eval w =
          ((atomicSlope cfg (θ₀ + ε) * (kktPoly (atomicInner cfg) (conj w)).re : ℝ) : ℂ) * w ^ 8 := by
        apply mul_left_cancel₀ hBw_ne
        calc ((polyB cfg).eval w) ^ 2 * S_cand.eval w
            = ((atomicSlope cfg (θ₀ + ε) : ℝ) : ℂ) * ((polyB cfg).eval w) ^ 2 *
                ((((kktPoly (atomicInner cfg) (conj w)).re : ℝ) : ℂ) * w ^ 8) := hBS_w
          _ = ((polyB cfg).eval w) ^ 2 *
                (((atomicSlope cfg (θ₀ + ε) * (kktPoly (atomicInner cfg) (conj w)).re : ℝ) : ℂ) * w ^ 8) := by
                push_cast; ring
      refine ⟨atomicSlope cfg (θ₀ + ε) * (kktPoly (atomicInner cfg) (conj w)).re, ?_, ?_⟩
      · exact mul_nonneg (atomicSlope_nonneg cfg (θ₀ + ε))
          (hkkt_nonneg (conj w) (by simpa using hw_norm))
      · rw [hSw, mul_assoc, ← zpow_natCast w 8, ← zpow_add₀ hw_ne,
          show ((8 : ℕ) : ℤ) + -(8 : ℤ) = 0 by norm_num, zpow_zero, mul_one]
    have hre_nonneg : 0 ≤ (S_cand.eval z * z ^ (-(8 : ℤ))).re := by
      have hre_t := (Complex.continuous_re.continuousAt.tendsto).comp hlim
      refine ge_of_tendsto hre_t ?_
      filter_upwards [hev] with ε ⟨y, hy0, hy⟩
      dsimp [Function.comp]; rw [hy, Complex.ofReal_re]; exact hy0
    have him_zero : (S_cand.eval z * z ^ (-(8 : ℤ))).im = 0 := by
      have him_t := (Complex.continuous_im.continuousAt.tendsto).comp hlim
      have h0 : Filter.Tendsto (fun _ : ℝ => (0 : ℝ))
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds 0) := tendsto_const_nhds
      refine tendsto_nhds_unique him_t (h0.congr' ?_)
      filter_upwards [hev] with ε ⟨y, _, hy⟩
      dsimp [Function.comp]; rw [hy, Complex.ofReal_im]
    refine ⟨(S_cand.eval z * z ^ (-(8 : ℤ))).re, hre_nonneg, ?_⟩
    have hc : S_cand.eval z * z ^ (-(8 : ℤ)) = ((S_cand.eval z * z ^ (-(8 : ℤ))).re : ℂ) :=
      Complex.ext rfl (by rw [him_zero, Complex.ofReal_im])
    rw [← hc, mul_assoc, ← zpow_natCast z 8, ← zpow_add₀ hz_ne,
      show -(8 : ℤ) + ((8 : ℕ) : ℤ) = 0 by norm_num, zpow_zero, mul_one]
  have hS_rec := poly_self_reciprocal_coeffs 8 S_cand hS_deg16 hS_real
  ext k
  unfold polyS
  rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk8 : k ≤ 8
  · rw [hS_le8 k hk8, Finset.sum_ite_eq]
    simp only [Finset.mem_range, Nat.lt_succ_of_le hk8, ↓reduceIte]
    have hright0 : (∑ x ∈ Finset.range 8,
        if k = 16 - x then (x : ℂ) * conj (taylorCoeff (atomicInner cfg) x) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx7 : x ≤ 7 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have hne : k ≠ 16 - x := by omega
      simp [hne]
    rw [hright0, add_zero]
  · by_cases hk16 : k ≤ 16
    · have hleft0 : (∑ x ∈ Finset.range 9,
          if k = x then (x : ℂ) * taylorCoeff (atomicInner cfg) x else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx8 : x ≤ 8 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        have hne : k ≠ x := by omega
        simp [hne]
      rw [hleft0, zero_add]
      have hcoeff_hi : S_cand.coeff k =
          ((16 - k : ℕ) : ℂ) * conj (taylorCoeff (atomicInner cfg) (16 - k)) := by
        have hr := hS_rec (16 - k) (by omega)
        rw [show 2 * 8 - (16 - k) = k by omega] at hr
        rw [hr, hS_le8 (16 - k) (by omega), map_mul, map_natCast]
      rw [hcoeff_hi]
      by_cases hk16_eq : k = 16
      · subst hk16_eq
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul]
        symm
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx0 : 16 = 16 - x
        · have h0 : x = 0 := by omega
          subst h0; simp
        · simp [hx0]
      · have hm_lt8 : 16 - k < 8 := by omega
        have hsum_hi : (∑ x ∈ Finset.range 8,
            if k = 16 - x then (x : ℂ) * conj (taylorCoeff (atomicInner cfg) x) else 0) =
            ((16 - k : ℕ) : ℂ) * conj (taylorCoeff (atomicInner cfg) (16 - k)) := by
          have heq_ite : ∀ x ∈ Finset.range 8,
              (if k = 16 - x then (x : ℂ) * conj (taylorCoeff (atomicInner cfg) x) else 0) =
                (if 16 - k = x then (x : ℂ) * conj (taylorCoeff (atomicInner cfg) x) else 0) := by
            intro x hx
            have hx7 : x ≤ 7 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
            by_cases h1 : k = 16 - x
            · have h2 : 16 - k = x := by omega
              rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
            · have h2 : 16 - k ≠ x := by omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
          rw [Finset.sum_congr rfl heq_ite, Finset.sum_ite_eq]
          simp [hm_lt8]
        rw [hsum_hi]
    · have hgt : 16 < k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hS_deg16 hgt)]
      have h1 : (∑ x ∈ Finset.range 9,
          if k = x then (x : ℂ) * taylorCoeff (atomicInner cfg) x else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have := Finset.mem_range.mp hx
        have hne : k ≠ x := by omega
        simp [hne]
      have h2 : (∑ x ∈ Finset.range 8,
          if k = 16 - x then (x : ℂ) * conj (taylorCoeff (atomicInner cfg) x) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : k ≠ 16 - x := by omega
        simp [hne]
      rw [h1, h2, add_zero]

/-! ## Boundary radial derivative formula (Lemma 2.1) -/

/-- Linear functional `L_8(Q) = ∑_{k=1}^8 k (Q_{8-k} + Q_{8+k})` extracting `kktRadialDeriv`. -/
def polyRadialFunctional (Q : Polynomial ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc (1 : ℕ) 8, (k : ℂ) * (Q.coeff (8 - k) + Q.coeff (8 + k))

private lemma polyRadialFunctional_add (P Q : Polynomial ℂ) :
    polyRadialFunctional (P + Q) = polyRadialFunctional P + polyRadialFunctional Q := by
  unfold polyRadialFunctional
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by simp [Polynomial.coeff_add]; ring

private lemma polyRadialFunctional_sub (P Q : Polynomial ℂ) :
    polyRadialFunctional (P - Q) = polyRadialFunctional P - polyRadialFunctional Q := by
  unfold polyRadialFunctional
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by simp [Polynomial.coeff_sub]; ring

private lemma polyRadialFunctional_C_mul (c : ℂ) (P : Polynomial ℂ) :
    polyRadialFunctional (Polynomial.C c * P) = c * polyRadialFunctional P := by
  unfold polyRadialFunctional
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by simp [Polynomial.coeff_C_mul]; ring

private lemma polyRadialFunctional_X_pow_eight :
    polyRadialFunctional (Polynomial.X ^ 8) = 0 := by
  unfold polyRadialFunctional
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hne1 : 8 - k ≠ 8 := by omega
  simp [Polynomial.coeff_X_pow, hne1]

private lemma polyRadialFunctional_X_sub_one_sq_mul_X_pow {m : ℕ} (hm : m ≤ 14) :
    polyRadialFunctional ((Polynomial.X - 1) ^ 2 * Polynomial.X ^ m) =
      if m = 7 then 2 else 0 := by
  have hexp : (Polynomial.X - (1 : Polynomial ℂ)) ^ 2 * Polynomial.X ^ m =
      Polynomial.X ^ (m + 2) - Polynomial.C 2 * Polynomial.X ^ (m + 1) + Polynomial.X ^ m := by
    simp only [map_ofNat]; ring
  rw [hexp, polyRadialFunctional_add, polyRadialFunctional_sub, polyRadialFunctional_C_mul]
  unfold polyRadialFunctional
  simp only [sum_Icc_one_eight, Polynomial.coeff_X_pow]
  interval_cases m <;> norm_num

private lemma polyRadialFunctional_X_sub_one_sq_mul {H : Polynomial ℂ} (hH : H.natDegree ≤ 14) :
    polyRadialFunctional ((Polynomial.X - 1) ^ 2 * H) = 2 * H.coeff 7 := by
  have hH_eq : H = ∑ m ∈ Finset.range 15, Polynomial.C (H.coeff m) * Polynomial.X ^ m := by
    simpa only [Polynomial.C_mul_X_pow_eq_monomial] using
      Polynomial.as_sum_range' H 15 (Nat.lt_succ_of_le hH)
  conv_lhs => rw [hH_eq, Finset.mul_sum]
  have hlin : ∀ s : Finset ℕ, (∀ m ∈ s, m ≤ 14) →
      polyRadialFunctional (∑ m ∈ s, (Polynomial.X - 1) ^ 2 * (Polynomial.C (H.coeff m) * Polynomial.X ^ m)) =
        ∑ m ∈ s, H.coeff m * (if m = 7 then (2 : ℂ) else 0) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      unfold polyRadialFunctional; simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, polyRadialFunctional_add,
        ih (fun m hm => hs m (Finset.mem_insert_of_mem hm)), Finset.sum_insert ha]
      congr 1
      rw [show (Polynomial.X - (1 : Polynomial ℂ)) ^ 2 * (Polynomial.C (H.coeff a) * Polynomial.X ^ a) =
          Polynomial.C (H.coeff a) * ((Polynomial.X - 1) ^ 2 * Polynomial.X ^ a) by ring,
        polyRadialFunctional_C_mul,
        polyRadialFunctional_X_sub_one_sq_mul_X_pow (hs a (Finset.mem_insert_self a s))]
  rw [hlin (Finset.range 15) (fun m hm => Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
  norm_num; ring

/-- **Xie Lemma 2.1 (`n = 8`)**:
if `(polyR cfg).eval z = ‖q.eval z‖^2 * z^8` on `𝕋` (`q.natDegree ≤ 8`) and `‖ζ‖ = 1`, writing
`q.comp (C ζ * X) = C (q.eval ζ) + (X - 1) * r` (`r.natDegree ≤ 7`) gives
`kktRadialDeriv (atomicInner cfg) (conj ζ) = 2 * Re(conj (q.eval ζ) * r.eval 1) - 2 * ∑_{l=0}^7 ‖r.coeff l‖^2`. -/
theorem kktRadialDeriv_eq_formula
    (cfg : AtomicConfig)
    {q : Polynomial ℂ} (_hq_deg : q.natDegree ≤ 8)
    (hq_eq : ∀ z : ℂ, ‖z‖ = 1 → (polyR cfg).eval z = ((‖q.eval z‖ ^ 2 : ℝ) : ℂ) * z ^ 8)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {r : Polynomial ℂ} (hr_deg : r.natDegree ≤ 7)
    (hr_eq : q.comp (Polynomial.C ζ * Polynomial.X) = Polynomial.C (q.eval ζ) + (Polynomial.X - 1) * r) :
    kktRadialDeriv (atomicInner cfg) (conj ζ) =
      2 * (conj (q.eval ζ) * r.eval 1).re - 2 * ∑ l ∈ Finset.range 8, ‖r.coeff l‖ ^ 2 := by
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
  have hζ_inv : conj ζ = ζ⁻¹ := conj_eq_inv_of_norm_eq_one hζ
  let Qζ : Polynomial ℂ :=
    Polynomial.C (ζ ^ (-(8 : ℤ))) * (polyR cfg).comp (Polynomial.C ζ * Polynomial.X)
  let qζ : Polynomial ℂ := q.comp (Polynomial.C ζ * Polynomial.X)
  let Q0 : ℂ := q.eval ζ
  let rStar : Polynomial ℂ :=
    ∑ l ∈ Finset.range 8, Polynomial.C (conj (r.coeff (7 - l))) * Polynomial.X ^ l
  let qζStar : Polynomial ℂ :=
    Polynomial.C (conj Q0) * Polynomial.X ^ 8 + (1 - Polynomial.X) * rStar
  have hQζ_prod : Qζ = qζ * qζStar := by
    apply poly_eq_of_eval_unit_circle
    intro u hu
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    have hu_inv : conj u = u⁻¹ := conj_eq_inv_of_norm_eq_one hu
    have hζu : ‖ζ * u‖ = 1 := by rw [norm_mul, hζ, hu, mul_one]
    have hLHS : Qζ.eval u = ((‖qζ.eval u‖ ^ 2 : ℝ) : ℂ) * u ^ 8 := by
      dsimp [Qζ, qζ]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        hq_eq (ζ * u) hζu, mul_pow]
      calc ζ ^ (-(8 : ℤ)) * (((‖q.eval (ζ * u)‖ ^ 2 : ℝ) : ℂ) * (ζ ^ 8 * u ^ 8))
          = (ζ ^ (-(8 : ℤ)) * ζ ^ (8 : ℕ)) * (((‖q.eval (ζ * u)‖ ^ 2 : ℝ) : ℂ) * u ^ 8) := by ring
        _ = ((‖q.eval (ζ * u)‖ ^ 2 : ℝ) : ℂ) * u ^ 8 := by
            rw [← zpow_natCast ζ 8, ← zpow_add₀ hζ_ne,
              show (-(8 : ℤ)) + ((8 : ℕ) : ℤ) = 0 by norm_num, zpow_zero, one_mul]
    have hrStar_eval : rStar.eval u = u ^ 7 * conj (r.eval u) := by
      dsimp [rStar]
      rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hr_deg),
        map_sum, sum_range_eight, sum_range_eight]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        map_mul, map_pow, hu_inv]
      field_simp [hu_ne]
      ring
    have hqζStar_eval : qζStar.eval u = u ^ 8 * conj (qζ.eval u) := by
      dsimp [qζStar]
      have hqζ_u : qζ.eval u = Q0 + (u - 1) * r.eval u := by
        dsimp [qζ, Q0]; rw [hr_eq]; simp
      rw [hqζ_u, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, hrStar_eval, map_add, map_mul, map_sub, map_one, hu_inv]
      field_simp [hu_ne]
    rw [hLHS, Polynomial.eval_mul, hqζStar_eval, ← mul_assoc, mul_comm (qζ.eval u) (u ^ 8),
      mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm (u ^ 8)]
  have hL_Qζ : (polyRadialFunctional Qζ).re = kktRadialDeriv (atomicInner cfg) (conj ζ) := by
    have hQζ_explicit : Qζ =
        (∑ k ∈ Finset.range 9,
          Polynomial.C (taylorCoeff (atomicInner cfg) k * ζ ^ ((k : ℤ) - 8)) * Polynomial.X ^ k) +
        (∑ k ∈ Finset.range 8,
          Polynomial.C (conj (taylorCoeff (atomicInner cfg) k) * ζ ^ (8 - (k : ℤ))) *
            Polynomial.X ^ (16 - k)) := by
      apply poly_eq_of_eval_unit_circle
      intro u _
      dsimp [Qζ]
      unfold polyR
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_add,
        Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
        Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, ← mul_assoc, mul_comm (ζ ^ (-(8 : ℤ))) (taylorCoeff (atomicInner cfg) k),
          mul_assoc, ← mul_assoc (ζ ^ (-(8 : ℤ))) (ζ ^ k), ← zpow_natCast ζ k,
          ← zpow_add₀ hζ_ne, show (-(8 : ℤ)) + (k : ℤ) = (k : ℤ) - 8 by ring, ← mul_assoc]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk7 : k ≤ 7 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub_z : (-(8 : ℤ)) + ((16 - k : ℕ) : ℤ) = 8 - (k : ℤ) := by omega
        rw [mul_pow, ← mul_assoc,
          mul_comm (ζ ^ (-(8 : ℤ))) (conj (taylorCoeff (atomicInner cfg) k)),
          mul_assoc, ← mul_assoc (ζ ^ (-(8 : ℤ))) (ζ ^ (16 - k)), ← zpow_natCast ζ (16 - k),
          ← zpow_add₀ hζ_ne, hsub_z, ← mul_assoc]
    have hcoeff_pair : ∀ m ∈ Finset.Icc (1 : ℕ) 8,
        Qζ.coeff (8 - m) + Qζ.coeff (8 + m) =
          taylorCoeff (atomicInner cfg) (8 - m) * (conj ζ) ^ m +
            conj (taylorCoeff (atomicInner cfg) (8 - m) * (conj ζ) ^ m) := by
      intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hm8⟩
      have hlow : Qζ.coeff (8 - m) = taylorCoeff (atomicInner cfg) (8 - m) * (conj ζ) ^ m := by
        rw [hQζ_explicit, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
        have hlt9 : 8 - m < 9 := by omega
        simp only [Finset.mem_range, hlt9, ↓reduceIte]
        have hr0 : (∑ x ∈ Finset.range 8,
            if 8 - m = 16 - x then conj (taylorCoeff (atomicInner cfg) x) * ζ ^ (8 - (x : ℤ)) else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hx7 : x ≤ 7 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
          have hne : 8 - m ≠ 16 - x := by omega
          simp [hne]
        have hsub_m : (((8 - m : ℕ) : ℤ) - 8) = -(m : ℤ) := by omega
        rw [hr0, add_zero, hζ_inv, inv_pow, ← zpow_natCast, ← zpow_neg, hsub_m]
      have hhi : Qζ.coeff (8 + m) = conj (taylorCoeff (atomicInner cfg) (8 - m) * (conj ζ) ^ m) := by
        rw [hQζ_explicit, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        have hl0 : (∑ x ∈ Finset.range 9,
            if 8 + m = x then taylorCoeff (atomicInner cfg) x * ζ ^ ((x : ℤ) - 8) else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hx8 : x ≤ 8 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
          have hne : 8 + m ≠ x := by omega
          simp [hne]
        rw [hl0, zero_add]
        have heq_ite : ∀ x ∈ Finset.range 8,
            (if 8 + m = 16 - x then conj (taylorCoeff (atomicInner cfg) x) * ζ ^ (8 - (x : ℤ)) else 0) =
              (if 8 - m = x then conj (taylorCoeff (atomicInner cfg) x) * ζ ^ (8 - (x : ℤ)) else 0) := by
          intro x hx
          have hx7 : x ≤ 7 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
          by_cases h1 : 8 + m = 16 - x
          · have h2 : 8 - m = x := by omega
            rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
          · have h2 : 8 - m ≠ x := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
        rw [Finset.sum_congr rfl heq_ite, Finset.sum_ite_eq]
        have hlt8 : 8 - m < 8 := by omega
        have hsub_m : (8 - ((8 - m : ℕ) : ℤ)) = ((m : ℕ) : ℤ) := by omega
        simp only [Finset.mem_range, hlt8, ↓reduceIte, map_mul, map_pow, Complex.conj_conj]
        rw [← zpow_natCast ζ m, hsub_m]
      rw [hlow, hhi]
    unfold polyRadialFunctional kktRadialDeriv
    have hsum_eq : (∑ k ∈ Finset.Icc (1 : ℕ) 8, (k : ℂ) * (Qζ.coeff (8 - k) + Qζ.coeff (8 + k))) =
        ((2 * ∑ k ∈ Finset.Icc (1 : ℕ) 8, (k : ℂ) * taylorCoeff (atomicInner cfg) (8 - k) * (conj ζ) ^ k).re : ℂ) := by
      rw [two_re_eq_add_conj, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hcoeff_pair k hk]
      simp only [map_mul, map_natCast]
      ring
    rw [hsum_eq, Complex.ofReal_re]
  rw [← hL_Qζ, hQζ_prod]
  have hdecomp : qζ * qζStar =
      Polynomial.C (Q0 * conj Q0) * Polynomial.X ^ 8 +
        Polynomial.C (conj Q0) * (Polynomial.X ^ 8 * ((Polynomial.X - 1) * r)) +
        Polynomial.C Q0 * ((1 - Polynomial.X) * rStar) -
        (Polynomial.X - 1) ^ 2 * (r * rStar) := by
    dsimp [qζ, qζStar]
    rw [hr_eq, Polynomial.C_mul]
    ring
  rw [hdecomp, polyRadialFunctional_sub, polyRadialFunctional_add, polyRadialFunctional_add,
    polyRadialFunctional_C_mul, polyRadialFunctional_C_mul, polyRadialFunctional_C_mul,
    polyRadialFunctional_X_pow_eight, mul_zero, zero_add]
  have hterm2 : polyRadialFunctional (Polynomial.X ^ 8 * ((Polynomial.X - 1) * r)) = r.eval 1 := by
    let P : Polynomial ℂ := (Polynomial.X - 1) * r
    have hP_deg : P.natDegree ≤ 8 :=
      (Polynomial.natDegree_mul_le).trans (by
        have h1 : (Polynomial.X - (1 : Polynomial ℂ)).natDegree = 1 := by
          simpa using Polynomial.natDegree_X_sub_C (1 : ℂ)
        omega)
    change polyRadialFunctional (Polynomial.X ^ 8 * P) = r.eval 1
    unfold polyRadialFunctional
    have hlow : ∀ k ∈ Finset.Icc (1 : ℕ) 8, (Polynomial.X ^ 8 * P).coeff (8 - k) = 0 := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hnot : ¬ (8 ≤ 8 - k) := by omega
      rw [mul_comm, Polynomial.coeff_mul_X_pow']
      simp [hnot]
    have hhi : ∀ k ∈ Finset.Icc (1 : ℕ) 8, (Polynomial.X ^ 8 * P).coeff (8 + k) = P.coeff k := by
      intro k _
      have hle : 8 ≤ 8 + k := by omega
      rw [mul_comm, Polynomial.coeff_mul_X_pow']
      simp [hle]
    have hsumP : (∑ k ∈ Finset.Icc (1 : ℕ) 8,
        (k : ℂ) * ((Polynomial.X ^ 8 * P).coeff (8 - k) + (Polynomial.X ^ 8 * P).coeff (8 + k))) =
        ∑ k ∈ Finset.Icc (1 : ℕ) 8, (k : ℂ) * P.coeff k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hlow k hk, hhi k hk, zero_add]
    rw [hsumP]
    have hder_eval : P.derivative.eval 1 = ∑ k ∈ Finset.Icc (1 : ℕ) 8, (k : ℂ) * P.coeff k := by
      have hP_sum : P = ∑ k ∈ Finset.range 9, Polynomial.C (P.coeff k) * Polynomial.X ^ k := by
        simpa only [Polynomial.C_mul_X_pow_eq_monomial] using
          Polynomial.as_sum_range' P 9 (Nat.lt_succ_of_le hP_deg)
      conv_lhs => rw [hP_sum]
      rw [map_sum, Polynomial.eval_finsetSum, sum_range_nine, sum_Icc_one_eight]
      simp
      ring
    rw [← hder_eval]
    dsimp [P]
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_one, sub_zero, one_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, sub_self, zero_mul, add_zero]
  have hterm3 : polyRadialFunctional ((1 - Polynomial.X) * rStar) = conj (r.eval 1) := by
    dsimp [rStar]
    unfold polyRadialFunctional
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hr_deg), map_sum,
      sum_range_eight, sum_range_eight, sum_Icc_one_eight]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add,
      one_mul, sub_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, one_pow]
    norm_num
    ring
  have hrr_deg : (r * rStar).natDegree ≤ 14 := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    have hrS_deg : rStar.natDegree ≤ 7 := by
      dsimp [rStar]
      refine natDegree_finset_sum_le _ _ 7 fun l hl => ?_
      have hl7 : l ≤ 7 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hl7
    omega
  have hrr_coeff7 : (r * rStar).coeff 7 = ∑ l ∈ Finset.range 8, ((‖r.coeff l‖ ^ 2 : ℝ) : ℂ) := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl7 : l ≤ 7 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hrs : rStar.coeff (7 - l) = conj (r.coeff l) := by
      dsimp [rStar]
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      have hlt8 : 7 - l < 8 := by omega
      simp [hlt8, show 7 - (7 - l) = l by omega]
    rw [hrs, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hterm2, hterm3, polyRadialFunctional_X_sub_one_sq_mul hrr_deg, hrr_coeff7]
  have hre_sum : (Q0 * conj (r.eval 1)) = conj (conj Q0 * r.eval 1) := by simp
  rw [hre_sum]
  simp only [Complex.sub_re, Complex.add_re, Complex.conj_re, ← Complex.ofReal_sum,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-! ## Individual mass bound `1 / 8 ≤ cfg.mass j` (Lemma 2.2) -/

/-- **Xie Lemma 2.2 (`n = 8`)**: every atom of an extremal `AtomicConfig` has `1 / 8 ≤ cfg.mass j`. -/
theorem extremizer_mass_ge_one_eighth
    (cfg : AtomicConfig) (hN_le8 : cfg.N ≤ 8) {M₈ : ℝ}
    (htc8 : taylorCoeff (atomicInner cfg) 8 = (M₈ : ℂ))
    (hkkt_nonneg : ∀ w : ℂ, ‖w‖ = 1 → 0 ≤ (kktPoly (atomicInner cfg) w).re)
    (hkkt_zero : ∀ j : Fin cfg.N, (kktPoly (atomicInner cfg) (cfgAtom cfg j)).re = 0) :
    ∀ j : Fin cfg.N, (1 / 8 : ℝ) ≤ cfg.mass j := by
  have hR_real : ∀ z : ℂ, ‖z‖ = 1 → ∃ x : ℝ, 0 ≤ x ∧ (polyR cfg).eval z = (x : ℂ) * z ^ 8 := by
    intro z hz
    refine ⟨(kktPoly (atomicInner cfg) (conj z)).re, ?_, polyR_eval_unit_circle cfg htc8 hz⟩
    exact hkkt_nonneg (conj z) (by simpa using hz)
  obtain ⟨q, hq_deg, hq_eq⟩ := fejer_riesz_poly 8 (polyR cfg) (polyR_natDegree_le cfg) hR_real
  have hR_ne : polyR cfg ≠ 0 := by
    intro h0
    have hc0 := polyR_coeff_le_eight cfg (Nat.zero_le 8)
    rw [h0, Polynomial.coeff_zero, taylorCoeff_zero] at hc0
    exact Complex.exp_ne_zero _ hc0.symm
  have hq_ne : q ≠ 0 := by
    intro hq0
    apply hR_ne
    apply poly_eq_of_eval_unit_circle
    intro z hz
    rw [hq_eq z hz, hq0]
    simp
  have hstat := stationary_poly_identity cfg hN_le8 htc8 hkkt_nonneg hkkt_zero
  intro j
  let ζ := cfgPole cfg j
  have hζ : ‖ζ‖ = 1 := norm_cfgPole cfg j
  have hζ_ne : ζ ≠ 0 := cfgPole_ne_zero cfg j
  have hq_root : q.eval ζ = 0 := by
    have hRζ := hq_eq ζ hζ
    rw [polyR_eval_unit_circle cfg htc8 hζ, conj_cfgPole, hkkt_zero j,
      Complex.ofReal_zero, zero_mul] at hRζ
    have h1 : ((‖q.eval ζ‖ ^ 2 : ℝ) : ℂ) = 0 :=
      (mul_eq_zero.mp hRζ.symm).resolve_right (pow_ne_zero 8 hζ_ne)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp h1))
  obtain ⟨uj, huj⟩ := Polynomial.dvd_iff_isRoot.mpr hq_root
  have huj_ne : uj ≠ 0 := by
    intro h0; rw [h0, mul_zero] at huj; exact hq_ne huj
  have huj_deg : uj.natDegree ≤ 7 := by
    have h1 : q.natDegree = 1 + uj.natDegree := by
      rw [huj, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero ζ) huj_ne,
        Polynomial.natDegree_X_sub_C]
    omega
  let rj : Polynomial ℂ := Polynomial.C ζ * uj.comp (Polynomial.C ζ * Polynomial.X)
  have hrj_deg : rj.natDegree ≤ 7 := by
    dsimp [rj]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_comp_le).trans ?_
    have : (Polynomial.C ζ * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    nlinarith
  have hrj_eq : q.comp (Polynomial.C ζ * Polynomial.X) =
      Polynomial.C (q.eval ζ) + (Polynomial.X - 1) * rj := by
    rw [hq_root, map_zero, zero_add]
    dsimp [rj]
    conv_lhs => rw [huj]
    rw [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    ring
  have hDh := kktRadialDeriv_eq_formula cfg hq_deg hq_eq hζ hrj_deg hrj_eq
  rw [conj_cfgPole, hq_root, map_zero, zero_mul, Complex.zero_re, mul_zero, zero_sub] at hDh
  have hrj_eval1 : ‖rj.eval 1‖ ^ 2 = ‖uj.eval ζ‖ ^ 2 := by
    dsimp [rj]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one,
      norm_mul, hζ, one_mul]
  have hrj_l2_pos : 0 < ∑ l ∈ Finset.range 8, ‖rj.coeff l‖ ^ 2 := by
    have hrj_ne : rj ≠ 0 := by
      intro hr0
      have hqζ0 : q.comp (Polynomial.C ζ * Polynomial.X) = 0 := by
        rw [hrj_eq, hq_root, hr0]; simp
      apply hq_ne
      apply poly_eq_of_eval_unit_circle
      intro w _
      have hev := congrArg (Polynomial.eval (ζ⁻¹ * w)) hqζ0
      simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_zero, ← mul_assoc, mul_inv_cancel₀ hζ_ne, one_mul] at hev
      simpa using hev
    have hl₀_ne : rj.coeff rj.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hrj_ne
    have hterm_pos : 0 < ‖rj.coeff rj.natDegree‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hl₀_ne)
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun l _ => sq_nonneg ‖rj.coeff l‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hrj_deg)))
  let ujStar : Polynomial ℂ :=
    ∑ l ∈ Finset.range 8, Polynomial.C (conj (uj.coeff (7 - l))) * Polynomial.X ^ l
  let Rj : Polynomial ℂ := -Polynomial.C (conj ζ) * uj * ujStar
  have hR_fac : polyR cfg = (Polynomial.X - Polynomial.C ζ) ^ 2 * Rj := by
    apply poly_eq_of_eval_unit_circle
    intro z hz
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
    have hz_inv : conj z = z⁻¹ := conj_eq_inv_of_norm_eq_one hz
    have hζ_inv : conj ζ = ζ⁻¹ := conj_eq_inv_of_norm_eq_one hζ
    have hujS_eval : ujStar.eval z = z ^ 7 * conj (uj.eval z) := by
      dsimp [ujStar]
      rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le huj_deg),
        map_sum, sum_range_eight, sum_range_eight]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        map_mul, map_pow, hz_inv]
      field_simp [hz_ne]
      ring
    rw [hq_eq z hz, huj]
    dsimp [Rj]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_neg, hujS_eval,
      norm_mul, mul_pow, Complex.ofReal_mul]
    have hnorm_lin : ((‖z - ζ‖ ^ 2 : ℝ) : ℂ) = -(z - ζ) ^ 2 * (conj ζ * z⁻¹) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, hz_inv, hζ_inv]
      field_simp [hz_ne, hζ_ne]
      ring
    have hnorm_u : ((‖uj.eval z‖ ^ 2 : ℝ) : ℂ) = uj.eval z * conj (uj.eval z) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rw [hnorm_lin, hnorm_u]
    field_simp [hz_ne]
  let Bj : Polynomial ℂ := ∏ m ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (cfgPole cfg m))
  have hB_fac : polyB cfg = (Polynomial.X - Polynomial.C ζ) * Bj := by
    unfold polyB
    exact (Finset.mul_prod_erase Finset.univ
      (fun m => Polynomial.X - Polynomial.C (cfgPole cfg m)) (Finset.mem_univ j)).symm
  have hcancel_sq : Bj ^ 2 * polyS cfg = polyA cfg * Rj := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero ζ))
    calc (Polynomial.X - Polynomial.C ζ) ^ 2 * (Bj ^ 2 * polyS cfg)
        = ((Polynomial.X - Polynomial.C ζ) * Bj) ^ 2 * polyS cfg := by ring
      _ = (polyB cfg) ^ 2 * polyS cfg := by rw [hB_fac]
      _ = polyA cfg * polyR cfg := hstat
      _ = (Polynomial.X - Polynomial.C ζ) ^ 2 * (polyA cfg * Rj) := by rw [hR_fac]; ring
  have hBj_ne : Bj.eval ζ ≠ 0 := by
    dsimp [Bj]
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun m hm => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    refine sub_ne_zero.mpr fun heq => ?_
    have hj_ne_m : m ≠ j := Finset.ne_of_mem_erase hm
    exact hj_ne_m (cfgPole_injective cfg heq.symm)
  have hA_ζ : (polyA cfg).eval ζ = -2 * (cfg.mass j : ℂ) * ζ ^ 2 * (Bj.eval ζ) ^ 2 := by
    unfold polyA
    rw [Polynomial.eval_neg, Polynomial.eval_finsetSum,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hrest : (∑ m ∈ Finset.univ.erase j,
        (Polynomial.C (2 * (cfg.mass m : ℂ) * cfgPole cfg m) * Polynomial.X *
          ∏ l ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (cfgPole cfg l)) ^ 2).eval ζ) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hjm : j ∈ Finset.univ.erase m :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hm).symm, Finset.mem_univ j⟩
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod]
      rw [← Finset.mul_prod_erase (Finset.univ.erase m) _ hjm]
      dsimp [ζ]
      simp
    rw [hrest, add_zero]
    dsimp [Bj, ζ]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_prod, Polynomial.eval_pow, Finset.prod_pow]
    ring
  have hRj_ζ : Rj.eval ζ = -ζ ^ 6 * ((‖uj.eval ζ‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [Rj, ujStar]
    have hζ_inv : conj ζ = ζ⁻¹ := conj_eq_inv_of_norm_eq_one hζ
    have hujS_ζ : (∑ l ∈ Finset.range 8,
        Polynomial.C (conj (uj.coeff (7 - l))) * Polynomial.X ^ l).eval ζ =
        ζ ^ 7 * conj (uj.eval ζ) := by
      rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le huj_deg),
        map_sum, sum_range_eight, sum_range_eight]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        map_mul, map_pow, hζ_inv]
      field_simp [hζ_ne]
      ring
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C,
      hujS_ζ, hζ_inv, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    field_simp [hζ_ne]
  have hS_ζ : (polyS cfg).eval ζ =
      ((-kktRadialDeriv (atomicInner cfg) (cfgAtom cfg j) : ℝ) : ℂ) * ζ ^ 8 := by
    rw [polyS_eval_unit_circle cfg htc8 hζ, conj_cfgPole, hkkt_zero j]
    push_cast; ring
  have hev_eq := congrArg (Polynomial.eval ζ) hcancel_sq
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_mul,
    hS_ζ, hA_ζ, hRj_ζ, hDh, ← hrj_eval1] at hev_eq
  have hscalar_c :
      (((2 * ∑ l ∈ Finset.range 8, ‖rj.coeff l‖ ^ 2 : ℝ)) : ℂ) =
        ((2 * cfg.mass j * ‖rj.eval 1‖ ^ 2 : ℝ) : ℂ) := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hBj_ne) (pow_ne_zero 8 hζ_ne))
    calc (Bj.eval ζ ^ 2 * ζ ^ 8) * (((2 * ∑ l ∈ Finset.range 8, ‖rj.coeff l‖ ^ 2 : ℝ)) : ℂ)
        = Bj.eval ζ ^ 2 *
            (((- -(2 * ∑ l ∈ Finset.range 8, ‖rj.coeff l‖ ^ 2) : ℝ) : ℂ) * ζ ^ 8) := by
            push_cast; ring
      _ = (-2 * (cfg.mass j : ℂ) * ζ ^ 2 * Bj.eval ζ ^ 2) *
            (-ζ ^ 6 * ((‖rj.eval 1‖ ^ 2 : ℝ) : ℂ)) := hev_eq
      _ = (Bj.eval ζ ^ 2 * ζ ^ 8) * ((2 * cfg.mass j * ‖rj.eval 1‖ ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
  have hmass_id : ∑ l ∈ Finset.range 8, ‖rj.coeff l‖ ^ 2 = cfg.mass j * ‖rj.eval 1‖ ^ 2 := by
    have hre := Complex.ofReal_inj.mp hscalar_c
    linarith
  have hrj1_pos : 0 < ‖rj.eval 1‖ ^ 2 := by
    by_contra hle
    have h0 : ‖rj.eval 1‖ ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg _)
    rw [h0, mul_zero] at hmass_id
    linarith [hrj_l2_pos]
  have hcs : ‖rj.eval 1‖ ^ 2 ≤ 8 * ∑ l ∈ Finset.range 8, ‖rj.coeff l‖ ^ 2 := by
    have hr1 : rj.eval 1 = ∑ l ∈ Finset.range 8, rj.coeff l := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hrj_deg)]
      simp
    have htri : ‖rj.eval 1‖ ≤ ∑ l ∈ Finset.range 8, ‖rj.coeff l‖ := by
      rw [hr1]; exact norm_sum_le _ _
    have hsq1 : ‖rj.eval 1‖ ^ 2 ≤ (∑ l ∈ Finset.range 8, ‖rj.coeff l‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (rj.eval 1)]) htri
    have hsq2 : (∑ l ∈ Finset.range 8, ‖rj.coeff l‖) ^ 2 ≤
        8 * ∑ l ∈ Finset.range 8, ‖rj.coeff l‖ ^ 2 := by
      let S : ℝ := ∑ l ∈ Finset.range 8, ‖rj.coeff l‖
      have hid : 8 * (∑ l ∈ Finset.range 8, ‖rj.coeff l‖ ^ 2) - S ^ 2 =
          8 * ∑ l ∈ Finset.range 8, (‖rj.coeff l‖ - S / 8) ^ 2 := by
        dsimp [S]
        rw [sum_range_eight, sum_range_eight, sum_range_eight]
        ring
      have hnn : 0 ≤ 8 * ∑ l ∈ Finset.range 8, (‖rj.coeff l‖ - S / 8) ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun l _ => sq_nonneg _)
      change S ^ 2 ≤ _
      linarith
    exact hsq1.trans hsq2
  rw [hmass_id] at hcs
  have h1 : 1 * ‖rj.eval 1‖ ^ 2 ≤ (8 * cfg.mass j) * ‖rj.eval 1‖ ^ 2 := by linarith
  have h2 : (1 : ℝ) ≤ 8 * cfg.mass j := le_of_mul_le_mul_right h1 hrj1_pos
  linarith

/-! ## Total mass bound `8 / cfg.N ≤ ∑ j, cfg.mass j` (Lemma 2.3) -/

/-- Away from the poles (`θ ∈ atomOpen cfg l`), an extremal configuration has `4 ≤ atomicSlope cfg θ`. -/
lemma extremizer_atomicSlope_ge_four
    (cfg : AtomicConfig) (hN_le8 : cfg.N ≤ 8) {M₈ : ℝ}
    (htc8 : taylorCoeff (atomicInner cfg) 8 = (M₈ : ℂ))
    (hkkt_nonneg : ∀ w : ℂ, ‖w‖ = 1 → 0 ≤ (kktPoly (atomicInner cfg) w).re)
    (hkkt_zero : ∀ j : Fin cfg.N, (kktPoly (atomicInner cfg) (cfgAtom cfg j)).re = 0)
    (l : Fin cfg.N) {θ : ℝ} (hθ : θ ∈ atomOpen cfg l) :
    (4 : ℝ) ≤ atomicSlope cfg θ := by
  have hR_real : ∀ z : ℂ, ‖z‖ = 1 → ∃ x : ℝ, 0 ≤ x ∧ (polyR cfg).eval z = (x : ℂ) * z ^ 8 := by
    intro z hz
    refine ⟨(kktPoly (atomicInner cfg) (conj z)).re, ?_, polyR_eval_unit_circle cfg htc8 hz⟩
    exact hkkt_nonneg (conj z) (by simpa using hz)
  obtain ⟨q, hq_deg, hq_eq⟩ := fejer_riesz_poly 8 (polyR cfg) (polyR_natDegree_le cfg) hR_real
  have hR_ne : polyR cfg ≠ 0 := by
    intro h0
    have hc0 := polyR_coeff_le_eight cfg (Nat.zero_le 8)
    rw [h0, Polynomial.coeff_zero, taylorCoeff_zero] at hc0
    exact Complex.exp_ne_zero _ hc0.symm
  have hq_ne : q ≠ 0 := by
    intro hq0; apply hR_ne; apply poly_eq_of_eval_unit_circle; intro z hz; rw [hq_eq z hz, hq0]; simp
  have hstat := stationary_poly_identity cfg hN_le8 htc8 hkkt_nonneg hkkt_zero
  let ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hζ : ‖ζ‖ = 1 := by dsimp [ζ]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  have hsin : ∀ j : Fin cfg.N, Real.sin ((θ - cfg.angle j) / 2) ≠ 0 :=
    fun j => sin_half_sub_ne_zero_of_mem_atomOpen cfg l hθ j
  have hBζ_ne : ((polyB cfg).eval ζ) ^ 2 ≠ 0 := by
    unfold polyB
    rw [Polynomial.eval_prod]
    refine pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    intro hsub0
    have heq : ζ = cfgPole cfg j := sub_eq_zero.mp hsub0
    dsimp [ζ, cfgPole] at heq
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨m, hm⟩ := heq
    have him : θ = cfg.angle j + (m : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hm; simp [mul_assoc] at this; linarith
    apply hsin j
    rw [show (θ - cfg.angle j) / 2 = (m : ℝ) * Real.pi by linarith]
    exact Real.sin_int_mul_pi m
  let qζ : Polynomial ℂ := q.comp (Polynomial.C ζ * Polynomial.X)
  have hqζ_deg : qζ.natDegree ≤ 8 := by
    dsimp [qζ]
    refine (Polynomial.natDegree_comp_le).trans ?_
    have : (Polynomial.C ζ * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    nlinarith
  have hqζ_1 : (qζ - Polynomial.C (q.eval ζ)).eval 1 = 0 := by
    dsimp [qζ]; simp
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hqζ_1
  rw [Polynomial.C_1] at hr
  have hr_eq : q.comp (Polynomial.C ζ * Polynomial.X) = Polynomial.C (q.eval ζ) + (Polynomial.X - 1) * r := by
    change qζ = _; exact eq_add_of_sub_eq' hr
  have hr_deg : r.natDegree ≤ 7 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · have h1 : (qζ - Polynomial.C (q.eval ζ)).natDegree = 1 + r.natDegree := by
        rw [hr, Polynomial.natDegree_mul (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℂ)) hr0]
        simpa using Polynomial.natDegree_X_sub_C (1 : ℂ)
      have h2 : (qζ - Polynomial.C (q.eval ζ)).natDegree ≤ 8 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le hqζ_deg (by simp))
      omega
  have hDh := kktRadialDeriv_eq_formula cfg hq_deg hq_eq hζ hr_deg hr_eq
  have hev := congrArg (Polynomial.eval ζ) hstat
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_mul,
    polyA_eval_exp_eq_slope_mul_polyB_sq cfg θ hsin,
    polyS_eval_unit_circle cfg htc8 hζ,
    hq_eq ζ hζ] at hev
  have hR_re : (kktPoly (atomicInner cfg) (conj ζ)).re = ‖q.eval ζ‖ ^ 2 := by
    have h1 := polyR_eval_unit_circle cfg htc8 hζ
    rw [hq_eq ζ hζ] at h1
    have h2 := mul_right_cancel₀ (pow_ne_zero 8 hζ_ne) h1
    exact (Complex.ofReal_inj.mp h2).symm
  rw [hR_re] at hev
  have hphase_eq : atomicSlope cfg θ * ‖q.eval ζ‖ ^ 2 =
      8 * ‖q.eval ζ‖ ^ 2 - kktRadialDeriv (atomicInner cfg) (conj ζ) := by
    have hc : ((atomicSlope cfg θ * ‖q.eval ζ‖ ^ 2 : ℝ) : ℂ) =
        (((8 * ‖q.eval ζ‖ ^ 2 - kktRadialDeriv (atomicInner cfg) (conj ζ) : ℝ)) : ℂ) := by
      apply mul_left_cancel₀ (mul_ne_zero hBζ_ne (pow_ne_zero 8 hζ_ne))
      calc ((polyB cfg).eval ζ ^ 2 * ζ ^ 8) * ((atomicSlope cfg θ * ‖q.eval ζ‖ ^ 2 : ℝ) : ℂ)
          = ((atomicSlope cfg θ : ℝ) : ℂ) * ((polyB cfg).eval ζ) ^ 2 *
              (((‖q.eval ζ‖ ^ 2 : ℝ) : ℂ) * ζ ^ 8) := by push_cast; ring
        _ = ((polyB cfg).eval ζ) ^ 2 *
              ((((8 * ‖q.eval ζ‖ ^ 2 - kktRadialDeriv (atomicInner cfg) (conj ζ) : ℝ)) : ℂ) * ζ ^ 8) :=
              hev.symm
        _ = ((polyB cfg).eval ζ ^ 2 * ζ ^ 8) *
              (((8 * ‖q.eval ζ‖ ^ 2 - kktRadialDeriv (atomicInner cfg) (conj ζ) : ℝ)) : ℂ) := by ring
    exact Complex.ofReal_inj.mp hc
  have hQ0_ne : q.eval ζ ≠ 0 := by
    intro h0
    rw [h0] at hphase_eq hDh
    norm_num at hphase_eq hDh
    have hl2_0 : ∑ l ∈ Finset.range 8, ‖r.coeff l‖ ^ 2 = 0 := by linarith
    have hr0 : r = 0 := by
      ext m
      rw [Polynomial.coeff_zero]
      by_cases hm7 : m ≤ 7
      · have hle := Finset.single_le_sum (fun k _ => sq_nonneg ‖r.coeff k‖)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hm7))
        rw [hl2_0] at hle
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hqζ0 : qζ = 0 := by
      change q.comp (Polynomial.C ζ * Polynomial.X) = 0
      rw [hr_eq, h0, hr0]; simp
    have hev_z : ∀ w : ℂ, q.eval w = 0 := by
      intro w
      have := congrArg (Polynomial.eval (ζ⁻¹ * w)) hqζ0
      dsimp [qζ] at this
      simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_zero, ← mul_assoc, mul_inv_cancel₀ hζ_ne, one_mul] at this
      exact this
    exact hq_ne (poly_eq_of_eval_unit_circle (fun w _ => by simp [hev_z w]))
  let Q0 : ℂ := q.eval ζ
  have hQ0_pos : 0 < ‖Q0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hQ0_ne)
  rw [hDh] at hphase_eq
  let u : ℕ → ℂ := fun m => r.coeff m / Q0
  have hr_coeff_eq : ∀ m ∈ Finset.range 8, r.coeff m = Q0 * u m :=
    fun m _ => (mul_div_cancel₀ _ hQ0_ne).symm
  have hr1_eq : conj Q0 * r.eval 1 = ((‖Q0‖ ^ 2 : ℝ) : ℂ) * ∑ m ∈ Finset.range 8, u m := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hr_deg), Finset.mul_sum]
    have h1 : (∑ m ∈ Finset.range 8, conj Q0 * (r.coeff m * 1 ^ m)) =
        ∑ m ∈ Finset.range 8, (conj Q0 * Q0) * u m := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [one_pow, mul_one, hr_coeff_eq m hm]; ring
    rw [h1, ← Finset.mul_sum, mul_comm (conj Q0) Q0, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hl2_eq : ∑ m ∈ Finset.range 8, ‖r.coeff m‖ ^ 2 =
      ‖Q0‖ ^ 2 * ∑ m ∈ Finset.range 8, ‖u m‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hr_coeff_eq m hm, norm_mul, mul_pow]
  rw [hr1_eq, Complex.re_ofReal_mul, Complex.re_sum, hl2_eq] at hphase_eq
  have hdiv : atomicSlope cfg θ =
      8 - 2 * (∑ m ∈ Finset.range 8, (u m).re) + 2 * (∑ m ∈ Finset.range 8, ‖u m‖ ^ 2) := by
    apply mul_right_cancel₀ hQ0_pos.ne'
    linarith
  rw [hdiv]
  have hnorm_u : ∀ m : ℕ, ‖u m‖ ^ 2 = (u m).re ^ 2 + (u m).im ^ 2 := by
    intro m
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  simp_rw [hnorm_u]
  have hid : 8 - 2 * (∑ m ∈ Finset.range 8, (u m).re) +
      2 * (∑ m ∈ Finset.range 8, ((u m).re ^ 2 + (u m).im ^ 2)) =
      4 + 2 * ∑ m ∈ Finset.range 8, (((u m).re - 1 / 2) ^ 2 + (u m).im ^ 2) := by
    rw [sum_range_eight, sum_range_eight, sum_range_eight]
    ring
  rw [hid]
  have hnn : 0 ≤ 2 * ∑ m ∈ Finset.range 8, (((u m).re - 1 / 2) ^ 2 + (u m).im ^ 2) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith

/-- On every open arc `atomOpen cfg l`, `atomicPhase cfg` vanishes at least once. -/
private lemma exists_zero_atomicPhase_atomOpen (cfg : AtomicConfig) (l : Fin cfg.N) :
    ∃ ψ ∈ atomOpen cfg l, atomicPhase cfg ψ = 0 := by
  let a := atomPoint cfg l.castSucc
  let b := atomPoint cfg l.succ
  have hab : a < b := atomPoint_strictMono cfg l.castSucc_lt_succ
  have ha_eq : a = cfg.angle l := atomPoint_castSucc cfg l
  obtain ⟨θ₁, hθ₁_mem, hθ₁_neg⟩ : ∃ θ₁ ∈ atomOpen cfg l, atomicPhase cfg θ₁ < 0 := by
    have hrest_sin : ∀ k ∈ Finset.univ.erase l, Real.sin ((a - cfg.angle k) / 2) ≠ 0 := by
      intro k hk
      have hkl : k ≠ l := Finset.ne_of_mem_erase hk
      rw [ha_eq]
      intro h0
      rw [Real.sin_eq_zero_iff] at h0
      obtain ⟨m, hm⟩ := h0
      have hdiff : cfg.angle l - cfg.angle k = (m : ℝ) * (2 * Real.pi) := by linarith
      have hlt2pi : |cfg.angle l - cfg.angle k| < 2 * Real.pi := by
        have h0' : cfg.angle ⟨0, by have := cfg.hN; omega⟩ ≤ min (cfg.angle l) (cfg.angle k) :=
          le_min (cfg.hangle_strict.monotone (Nat.zero_le l.1))
            (cfg.hangle_strict.monotone (Nat.zero_le k.1))
        have hN' : max (cfg.angle l) (cfg.angle k) ≤ cfg.angle ⟨cfg.N - 1, by have := cfg.hN; omega⟩ :=
          max_le (cfg.hangle_strict.monotone (by change l.1 ≤ cfg.N - 1; omega))
            (cfg.hangle_strict.monotone (by change k.1 ≤ cfg.N - 1; omega))
        have hmx1 := le_max_left (cfg.angle l) (cfg.angle k)
        have hmx2 := le_max_right (cfg.angle l) (cfg.angle k)
        have hmn1 := min_le_left (cfg.angle l) (cfg.angle k)
        have hmn2 := min_le_right (cfg.angle l) (cfg.angle k)
        exact abs_lt.mpr ⟨by linarith [cfg.hangle_span], by linarith [cfg.hangle_span]⟩
      have hm0 : m = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have h2 : |cfg.angle l - cfg.angle k| = |(m : ℝ)| * (2 * Real.pi) := by
          rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        nlinarith [Real.two_le_pi]
      subst hm0; simp at hdiff
      exact hkl (cfg.hangle_strict.injective (sub_eq_zero.mp hdiff).symm)
    let restFun : ℝ → ℝ := fun θ =>
      -∑ k ∈ Finset.univ.erase l,
        cfg.mass k * (Real.cos ((θ - cfg.angle k) / 2) / Real.sin ((θ - cfg.angle k) / 2))
    have hsum_cont_aux : ∀ s : Finset (Fin cfg.N),
        (∀ k ∈ s, Real.sin ((a - cfg.angle k) / 2) ≠ 0) →
        ContinuousAt (fun θ => ∑ k ∈ s,
          cfg.mass k * (Real.cos ((θ - cfg.angle k) / 2) / Real.sin ((θ - cfg.angle k) / 2))) a := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert k s hk ih =>
        have h1 : ContinuousAt (fun θ =>
            cfg.mass k * (Real.cos ((θ - cfg.angle k) / 2) / Real.sin ((θ - cfg.angle k) / 2))) a := by
          have hc1 : Continuous (fun θ => Real.cos ((θ - cfg.angle k) / 2)) := by fun_prop
          have hc2 : Continuous (fun θ => Real.sin ((θ - cfg.angle k) / 2)) := by fun_prop
          exact continuousAt_const.mul (hc1.continuousAt.div hc2.continuousAt (hs k (Finset.mem_insert_self k s)))
        have h2 := ih (fun m hm => hs m (Finset.mem_insert_of_mem hm))
        have hadd := h1.fun_add h2
        simpa only [Finset.sum_insert hk] using hadd
    have hrest_cont : ContinuousAt restFun a :=
      (hsum_cont_aux (Finset.univ.erase l) hrest_sin).neg
    have hev1 : ∀ᶠ θ in nhdsWithin a (Set.Ioi a), restFun θ < |restFun a| + 1 := by
      have h := hrest_cont.eventually (gt_mem_nhds (by linarith [le_abs_self (restFun a)] : restFun a < |restFun a| + 1))
      exact h.filter_mono nhdsWithin_le_nhds
    have hev2 : ∀ᶠ θ in nhdsWithin a (Set.Ioi a),
        |restFun a| + 2 < cfg.mass l * (Real.cos ((θ - a) / 2) / Real.sin ((θ - a) / 2)) := by
      have hsin0 : Filter.Tendsto (fun θ => Real.sin ((θ - a) / 2)) (nhds a) (nhds 0) := by
        have hc : Continuous (fun θ => Real.sin ((θ - a) / 2)) := by fun_prop
        simpa using hc.tendsto a
      have hsin_pos : ∀ᶠ θ in nhdsWithin a (Set.Ioi a), 0 < Real.sin ((θ - a) / 2) := by
        filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : a < a + 2 * Real.pi)] with θ hθ
        rcases Set.mem_Ioo.mp hθ with ⟨h1, h2⟩
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hsin_gt : Filter.Tendsto (fun θ => Real.sin ((θ - a) / 2))
          (nhdsWithin a (Set.Ioi a)) (nhdsWithin 0 (Set.Ioi 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hsin0.mono_left nhdsWithin_le_nhds) hsin_pos
      have hinv := (tendsto_inv_nhdsGT_zero.comp hsin_gt).eventually
        (Filter.eventually_gt_atTop (2 * (|restFun a| + 2) / cfg.mass l))
      have hcos_t : ContinuousAt (fun θ => cfg.mass l * Real.cos ((θ - a) / 2)) a := by
        have hc : Continuous (fun θ => cfg.mass l * Real.cos ((θ - a) / 2)) := by fun_prop
        exact hc.continuousAt
      have hcos_ev : ∀ᶠ θ in nhdsWithin a (Set.Ioi a),
          cfg.mass l / 2 < cfg.mass l * Real.cos ((θ - a) / 2) := by
        have h0 : cfg.mass l / 2 < cfg.mass l * Real.cos ((a - a) / 2) := by
          simp; linarith [cfg.hmass l]
        exact (hcos_t.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hsin_pos, hinv, hcos_ev] with θ hsp hinv_gt hcos_gt
      dsimp [Function.comp] at hinv_gt
      have hm_pos : 0 < cfg.mass l := cfg.hmass l
      have hmul1 : (cfg.mass l / 2) * (2 * (|restFun a| + 2) / cfg.mass l) <
          (cfg.mass l * Real.cos ((θ - a) / 2)) * (Real.sin ((θ - a) / 2))⁻¹ :=
        mul_lt_mul'' hcos_gt hinv_gt (by positivity) (by positivity)
      have hcancel : (cfg.mass l / 2) * (2 * (|restFun a| + 2) / cfg.mass l) = |restFun a| + 2 := by
        field_simp [hm_pos.ne']
      rw [hcancel, ← div_eq_mul_inv, mul_div_assoc] at hmul1
      exact hmul1
    have hev_mem : ∀ᶠ θ in nhdsWithin a (Set.Ioi a), θ ∈ atomOpen cfg l :=
      Ioo_mem_nhdsGT hab
    obtain ⟨θ₁, ⟨h1, h2, hmem⟩⟩ := (hev1.and (hev2.and hev_mem)).exists
    refine ⟨θ₁, hmem, ?_⟩
    have hsplit : atomicPhase cfg θ₁ =
        restFun θ₁ - cfg.mass l * (Real.cos ((θ₁ - a) / 2) / Real.sin ((θ₁ - a) / 2)) := by
      unfold atomicPhase
      dsimp [restFun]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l), ha_eq]
      ring
    linarith
  obtain ⟨θ₂, hθ₂_gt, hθ₂_lt_b, hθ₂_pos⟩ : ∃ θ₂, θ₁ < θ₂ ∧ θ₂ < b ∧ 0 < atomicPhase cfg θ₂ := by
    let jR : Fin cfg.N :=
      if hlt : l.1 + 1 < cfg.N then ⟨l.1 + 1, hlt⟩ else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one cfg.hN⟩
    have hjR_cot : ∀ θ : ℝ,
        Real.cos ((θ - cfg.angle jR) / 2) / Real.sin ((θ - cfg.angle jR) / 2) =
          Real.cos ((θ - b) / 2) / Real.sin ((θ - b) / 2) := by
      intro θ
      dsimp [jR, b]
      by_cases hlt : l.1 + 1 < cfg.N
      · simp [atomPoint, hlt]
      · simp only [hlt, ↓reduceDIte, atomPoint, Fin.val_succ, AtomicConfig.firstAngle]
        have harg : (θ - cfg.angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one cfg.hN⟩) / 2 =
            (θ - (cfg.angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one cfg.hN⟩ + 2 * Real.pi)) / 2 + Real.pi := by
          ring
        rw [harg, Real.cos_add_pi, Real.sin_add_pi, neg_div_neg_eq]
    have hrest_sin : ∀ k ∈ Finset.univ.erase jR, Real.sin ((b - cfg.angle k) / 2) ≠ 0 := by
      intro k hk
      have hkj : k ≠ jR := Finset.ne_of_mem_erase hk
      intro h0
      rw [Real.sin_eq_zero_iff] at h0
      obtain ⟨m, hm⟩ := h0
      by_cases hlt : l.1 + 1 < cfg.N
      · have hb_eq : b = cfg.angle ⟨l.1 + 1, hlt⟩ := by dsimp [b]; simp [atomPoint, hlt]
        have hjR_eq : jR = ⟨l.1 + 1, hlt⟩ := by dsimp [jR]; simp [hlt]
        rw [hb_eq] at hm
        have hdiff : cfg.angle ⟨l.1 + 1, hlt⟩ - cfg.angle k = (m : ℝ) * (2 * Real.pi) := by linarith
        have hlt2pi : |cfg.angle ⟨l.1 + 1, hlt⟩ - cfg.angle k| < 2 * Real.pi := by
          have h0' : cfg.angle ⟨0, by have := cfg.hN; omega⟩ ≤
              min (cfg.angle ⟨l.1 + 1, hlt⟩) (cfg.angle k) :=
            le_min (cfg.hangle_strict.monotone (Nat.zero_le _))
              (cfg.hangle_strict.monotone (Nat.zero_le k.1))
          have hN' : max (cfg.angle ⟨l.1 + 1, hlt⟩) (cfg.angle k) ≤
              cfg.angle ⟨cfg.N - 1, by have := cfg.hN; omega⟩ :=
            max_le (cfg.hangle_strict.monotone (by change l.1 + 1 ≤ cfg.N - 1; omega))
              (cfg.hangle_strict.monotone (by change k.1 ≤ cfg.N - 1; omega))
          have hmx1 := le_max_left (cfg.angle ⟨l.1 + 1, hlt⟩) (cfg.angle k)
          have hmx2 := le_max_right (cfg.angle ⟨l.1 + 1, hlt⟩) (cfg.angle k)
          have hmn1 := min_le_left (cfg.angle ⟨l.1 + 1, hlt⟩) (cfg.angle k)
          have hmn2 := min_le_right (cfg.angle ⟨l.1 + 1, hlt⟩) (cfg.angle k)
          exact abs_lt.mpr ⟨by linarith [cfg.hangle_span], by linarith [cfg.hangle_span]⟩
        have hm0 : m = 0 := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          have h2 : |cfg.angle ⟨l.1 + 1, hlt⟩ - cfg.angle k| = |(m : ℝ)| * (2 * Real.pi) := by
            rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          nlinarith [Real.two_le_pi]
        subst hm0; simp at hdiff
        exact hkj ((cfg.hangle_strict.injective (sub_eq_zero.mp hdiff).symm).trans hjR_eq.symm)
      · have hb_eq : b = cfg.angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one cfg.hN⟩ + 2 * Real.pi := by
          dsimp [b]; simp [atomPoint, hlt, AtomicConfig.firstAngle]
        have hjR_eq : jR = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one cfg.hN⟩ := by dsimp [jR]; simp [hlt]
        have hk_pos : (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one cfg.hN⟩ : Fin cfg.N) < k :=
          lt_of_le_of_ne (Nat.zero_le k.1) (Ne.symm (by rwa [← hjR_eq]))
        have hpos_d : 0 < b - cfg.angle k := by
          rw [hb_eq]
          have hkN : cfg.angle k ≤ cfg.angle ⟨cfg.N - 1, by have := cfg.hN; omega⟩ :=
            cfg.hangle_strict.monotone (by change k.1 ≤ cfg.N - 1; omega)
          linarith [cfg.hangle_span]
        have hlt_d : b - cfg.angle k < 2 * Real.pi := by
          rw [hb_eq]
          have := cfg.hangle_strict hk_pos
          linarith
        have hdiff : b - cfg.angle k = (m : ℝ) * (2 * Real.pi) := by linarith
        have hm0 : m = 0 := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          have h2 : |b - cfg.angle k| = |(m : ℝ)| * (2 * Real.pi) := by
            rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          rw [abs_of_pos hpos_d] at h2
          nlinarith [Real.two_le_pi]
        subst hm0; simp at hdiff; linarith
    let restFunR : ℝ → ℝ := fun θ =>
      -∑ k ∈ Finset.univ.erase jR,
        cfg.mass k * (Real.cos ((θ - cfg.angle k) / 2) / Real.sin ((θ - cfg.angle k) / 2))
    have hsum_cont_auxR : ∀ s : Finset (Fin cfg.N),
        (∀ k ∈ s, Real.sin ((b - cfg.angle k) / 2) ≠ 0) →
        ContinuousAt (fun θ => ∑ k ∈ s,
          cfg.mass k * (Real.cos ((θ - cfg.angle k) / 2) / Real.sin ((θ - cfg.angle k) / 2))) b := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert k s hk ih =>
        have h1 : ContinuousAt (fun θ =>
            cfg.mass k * (Real.cos ((θ - cfg.angle k) / 2) / Real.sin ((θ - cfg.angle k) / 2))) b := by
          have hc1 : Continuous (fun θ => Real.cos ((θ - cfg.angle k) / 2)) := by fun_prop
          have hc2 : Continuous (fun θ => Real.sin ((θ - cfg.angle k) / 2)) := by fun_prop
          exact continuousAt_const.mul (hc1.continuousAt.div hc2.continuousAt (hs k (Finset.mem_insert_self k s)))
        have h2 := ih (fun m hm => hs m (Finset.mem_insert_of_mem hm))
        have hadd := h1.fun_add h2
        simpa only [Finset.sum_insert hk] using hadd
    have hrest_cont : ContinuousAt restFunR b :=
      (hsum_cont_auxR (Finset.univ.erase jR) hrest_sin).neg
    have hev1 : ∀ᶠ θ in nhdsWithin b (Set.Iio b), -(|restFunR b| + 1) < restFunR θ := by
      have h := hrest_cont.eventually (lt_mem_nhds (by linarith [le_abs_self (-restFunR b), abs_neg (restFunR b)] : -(|restFunR b| + 1) < restFunR b))
      exact h.filter_mono nhdsWithin_le_nhds
    have hev2 : ∀ᶠ θ in nhdsWithin b (Set.Iio b),
        |restFunR b| + 2 < -(cfg.mass jR * (Real.cos ((θ - b) / 2) / Real.sin ((θ - b) / 2))) := by
      have hsin0 : Filter.Tendsto (fun θ => Real.sin ((b - θ) / 2)) (nhds b) (nhds 0) := by
        have hc : Continuous (fun θ => Real.sin ((b - θ) / 2)) := by fun_prop
        simpa using hc.tendsto b
      have hsin_pos : ∀ᶠ θ in nhdsWithin b (Set.Iio b), 0 < Real.sin ((b - θ) / 2) := by
        filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : b - 2 * Real.pi < b)] with θ hθ
        rcases Set.mem_Ioo.mp hθ with ⟨h1, h2⟩
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hsin_gt : Filter.Tendsto (fun θ => Real.sin ((b - θ) / 2))
          (nhdsWithin b (Set.Iio b)) (nhdsWithin 0 (Set.Ioi 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hsin0.mono_left nhdsWithin_le_nhds) hsin_pos
      have hinv := (tendsto_inv_nhdsGT_zero.comp hsin_gt).eventually
        (Filter.eventually_gt_atTop (2 * (|restFunR b| + 2) / cfg.mass jR))
      have hcos_t : ContinuousAt (fun θ => cfg.mass jR * Real.cos ((b - θ) / 2)) b := by
        have hc : Continuous (fun θ => cfg.mass jR * Real.cos ((b - θ) / 2)) := by fun_prop
        exact hc.continuousAt
      have hcos_ev : ∀ᶠ θ in nhdsWithin b (Set.Iio b),
          cfg.mass jR / 2 < cfg.mass jR * Real.cos ((b - θ) / 2) := by
        have h0 : cfg.mass jR / 2 < cfg.mass jR * Real.cos ((b - b) / 2) := by
          simp; linarith [cfg.hmass jR]
        exact (hcos_t.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hsin_pos, hinv, hcos_ev] with θ hsp hinv_gt hcos_gt
      dsimp [Function.comp] at hinv_gt
      have hm_pos : 0 < cfg.mass jR := cfg.hmass jR
      have hmul1 : (cfg.mass jR / 2) * (2 * (|restFunR b| + 2) / cfg.mass jR) <
          (cfg.mass jR * Real.cos ((b - θ) / 2)) * (Real.sin ((b - θ) / 2))⁻¹ :=
        mul_lt_mul'' hcos_gt hinv_gt (by positivity) (by positivity)
      have hcancel : (cfg.mass jR / 2) * (2 * (|restFunR b| + 2) / cfg.mass jR) = |restFunR b| + 2 := by
        field_simp [hm_pos.ne']
      rw [hcancel, ← div_eq_mul_inv, mul_div_assoc] at hmul1
      have harg : (θ - b) / 2 = -((b - θ) / 2) := by ring
      rw [harg, Real.cos_neg, Real.sin_neg, div_neg, mul_neg, neg_neg]
      exact hmul1
    have hev_mem : ∀ᶠ θ in nhdsWithin b (Set.Iio b), θ ∈ Set.Ioo θ₁ b :=
      Ioo_mem_nhdsLT hθ₁_mem.2
    obtain ⟨θ₂, ⟨h1, h2, hmem⟩⟩ := (hev1.and (hev2.and hev_mem)).exists
    rcases Set.mem_Ioo.mp hmem with ⟨hgt1, hltb⟩
    refine ⟨θ₂, hgt1, hltb, ?_⟩
    have hsplit : atomicPhase cfg θ₂ =
        restFunR θ₂ - cfg.mass jR * (Real.cos ((θ₂ - b) / 2) / Real.sin ((θ₂ - b) / 2)) := by
      unfold atomicPhase
      dsimp [restFunR]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jR), hjR_cot θ₂]
      ring
    linarith
  have hsub : Set.Icc θ₁ θ₂ ⊆ atomOpen cfg l :=
    fun θ hθ => ⟨lt_of_lt_of_le hθ₁_mem.1 hθ.1, lt_of_le_of_lt hθ.2 hθ₂_lt_b⟩
  have hcont : ContinuousOn (atomicPhase cfg) (Set.Icc θ₁ θ₂) :=
    (continuousOn_atomicPhase_atomOpen cfg l).mono hsub
  have h0_mem : (0 : ℝ) ∈ Set.Icc (atomicPhase cfg θ₁) (atomicPhase cfg θ₂) :=
    ⟨hθ₁_neg.le, hθ₂_pos.le⟩
  obtain ⟨ψ, hψ_mem, hψ0⟩ := intermediate_value_Icc hθ₂_gt.le hcont h0_mem
  exact ⟨ψ, hsub hψ_mem, hψ0⟩

private lemma derivative_prod_X_sub_C {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (β : ι → ℂ) (l : ι) (hl : l ∈ s) :
    (∏ m ∈ s, (Polynomial.X - Polynomial.C (β m))).derivative.eval (β l) =
      ∏ m ∈ s.erase l, (β l - β m) := by
  rw [← Finset.mul_prod_erase s (fun m => Polynomial.X - Polynomial.C (β m)) hl,
    Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun m _ => by simp

/-- **Exact Reciprocal Total-Mass Identity**:
if `ψ : Fin cfg.N → ℝ` chooses the zero `ψ l ∈ atomOpen cfg l` of `atomicPhase cfg` on each arc,
then `∑ l : Fin cfg.N, (∑ j, cfg.mass j) / atomicSlope cfg (ψ l) = 2`. -/
lemma reciprocal_atomicSlope_sum_eq_two (cfg : AtomicConfig)
    (ψ : Fin cfg.N → ℝ)
    (hψ_mem : ∀ l : Fin cfg.N, ψ l ∈ atomOpen cfg l)
    (hψ_zero : ∀ l : Fin cfg.N, atomicPhase cfg (ψ l) = 0) :
    ∑ l : Fin cfg.N, (∑ j : Fin cfg.N, cfg.mass j) / atomicSlope cfg (ψ l) = 2 := by
  let t : ℝ := ∑ j : Fin cfg.N, cfg.mass j
  have ht_pos : 0 < t := Finset.sum_pos (fun j _ => cfg.hmass j)
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one cfg.hN⟩, Finset.mem_univ _⟩
  let β : Fin cfg.N → ℂ := fun l => Complex.exp (Complex.I * (ψ l : ℂ))
  have hβ_norm : ∀ l : Fin cfg.N, ‖β l‖ = 1 := by
    intro l; dsimp [β]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hβ_ne : ∀ l : Fin cfg.N, β l ≠ 0 := fun _ => Complex.exp_ne_zero _
  have hβ_inj : Function.Injective β := by
    intro l1 l2 heq
    by_contra hne
    have hdisj := atomOpen_pairwiseDisjoint cfg hne
    have hsub1 := atomOpen_subset cfg l1 (hψ_mem l1)
    have hsub2 := atomOpen_subset cfg l2 (hψ_mem l2)
    dsimp [β] at heq
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨m, hm⟩ := heq
    have him : ψ l1 = ψ l2 + (m : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hm; simp [mul_assoc] at this; linarith
    have hm0 : m = 0 := by
      by_contra hm_ne
      rcases Set.mem_Ioo.mp hsub1 with ⟨ha1, hb1⟩
      rcases Set.mem_Ioo.mp hsub2 with ⟨ha2, hb2⟩
      have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
      have h2 : |ψ l1 - ψ l2| < 2 * Real.pi := abs_lt.mpr ⟨by linarith, by linarith⟩
      have h3 : |ψ l1 - ψ l2| = |(m : ℝ)| * (2 * Real.pi) := by
        rw [show ψ l1 - ψ l2 = (m : ℝ) * (2 * Real.pi) by linarith,
          abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [Real.two_le_pi]
    subst hm0; simp at him
    exact Set.disjoint_left.mp hdisj (hψ_mem l1) (him ▸ hψ_mem l2)
  let PH : Polynomial ℂ :=
    -∑ j : Fin cfg.N,
      Polynomial.C (cfg.mass j : ℂ) * (Polynomial.C (cfgPole cfg j) + Polynomial.X) *
        ∏ m ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (cfgPole cfg m))
  let Pi_β : Polynomial ℂ := ∏ l : Fin cfg.N, (Polynomial.X - Polynomial.C (β l))
  have hPH_arc : ∀ (l : Fin cfg.N) {θ : ℝ}, θ ∈ atomOpen cfg l →
      PH.eval (Complex.exp (Complex.I * (θ : ℂ))) =
        (polyB cfg).eval (Complex.exp (Complex.I * (θ : ℂ))) * (-Complex.I * (atomicPhase cfg θ : ℂ)) := by
    intro l θ hθ
    let z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    dsimp [PH]
    unfold polyB atomicPhase
    rw [Polynomial.eval_neg, Polynomial.eval_finsetSum, Polynomial.eval_prod,
      Complex.ofReal_neg, Complex.ofReal_sum, mul_neg, neg_mul, neg_neg,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_prod, Polynomial.eval_sub]
    have hprod_split :
        ∏ i : Fin cfg.N, (z - cfgPole cfg i) =
          (z - cfgPole cfg j) * ∏ m ∈ Finset.univ.erase j, (z - cfgPole cfg m) :=
      (Finset.mul_prod_erase Finset.univ (fun i => z - cfgPole cfg i) (Finset.mem_univ j)).symm
    rw [hprod_split]
    let δ : ℝ := (θ - cfg.angle j) / 2
    let u : ℂ := Complex.exp (Complex.I * (((θ + cfg.angle j) / 2 : ℝ) : ℂ))
    have hz_eq : z = u * Complex.exp ((δ : ℂ) * Complex.I) := by
      dsimp [z, u, δ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hζ_eq : cfgPole cfg j = u * Complex.exp ((-δ : ℝ) * Complex.I) := by
      dsimp [cfgPole, u, δ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hsum_z : cfgPole cfg j + z = u * (2 * (Real.cos δ : ℂ)) := by
      rw [hz_eq, hζ_eq, Complex.exp_mul_I, Complex.exp_mul_I]
      push_cast; rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]; ring
    have hdiff_z : z - cfgPole cfg j = u * (2 * Complex.I * (Real.sin δ : ℂ)) := by
      rw [hz_eq, hζ_eq, Complex.exp_mul_I, Complex.exp_mul_I]
      push_cast; rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]; ring
    have hsin_ne : (Real.sin δ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sin_half_sub_ne_zero_of_mem_atomOpen cfg l hθ j)
    have hcot : -(cfgPole cfg j + z) = Complex.I * ((Real.cos δ / Real.sin δ : ℝ) : ℂ) * (z - cfgPole cfg j) := by
      rw [hsum_z, hdiff_z, Complex.ofReal_div]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      field_simp [hsin_ne]
      rw [hI2]
      ring
    calc
      -((cfg.mass j : ℂ) * (cfgPole cfg j + z) * ∏ m ∈ Finset.univ.erase j, (z - cfgPole cfg m))
          = (cfg.mass j : ℂ) * (-(cfgPole cfg j + z)) * ∏ m ∈ Finset.univ.erase j, (z - cfgPole cfg m) := by ring
      _ = ((z - cfgPole cfg j) * ∏ m ∈ Finset.univ.erase j, (z - cfgPole cfg m)) *
            (Complex.I * ((cfg.mass j * (Real.cos δ / Real.sin δ) : ℝ) : ℂ)) := by
            rw [hcot, Complex.ofReal_mul]; ring
  have hPH_roots : ∀ l : Fin cfg.N, PH.eval (β l) = 0 := by
    intro l
    dsimp [β]
    rw [hPH_arc l (hψ_mem l), hψ_zero l]
    simp
  have hPH_coeff_hi : ∀ k : ℕ, cfg.N ≤ k →
      (PH + Polynomial.C (t : ℂ) * Pi_β).coeff k = 0 := by
    intro k hk
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
    by_cases hkeq : k = cfg.N
    · subst hkeq
      have hPi_N : Pi_β.coeff cfg.N = 1 := by
        have hmon : Pi_β.Monic :=
          Polynomial.monic_prod_of_monic _ _ (fun l _ => Polynomial.monic_X_sub_C (β l))
        have hdeg : Pi_β.natDegree = cfg.N := by
          dsimp [Pi_β]
          rw [Polynomial.natDegree_prod _ _ (fun l _ => Polynomial.X_sub_C_ne_zero _)]
          simp
        rw [← hdeg]; exact hmon.leadingCoeff
      have hPH_N : PH.coeff cfg.N = -(t : ℂ) := by
        dsimp [PH, t]
        rw [Polynomial.coeff_neg, Polynomial.finsetSum_coeff, Complex.ofReal_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        let Qj : Polynomial ℂ :=
          (Polynomial.C (cfgPole cfg j) + Polynomial.X) *
            ∏ m ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (cfgPole cfg m))
        rw [mul_assoc]
        change (Polynomial.C (cfg.mass j : ℂ) * Qj).coeff cfg.N = (cfg.mass j : ℂ)
        rw [Polynomial.coeff_C_mul]
        have hQj_mon : Qj.Monic := by
          dsimp [Qj]
          rw [add_comm]
          exact (Polynomial.monic_X_add_C _).mul
            (Polynomial.monic_prod_of_monic _ _ (fun m _ => Polynomial.monic_X_sub_C _))
        have hQj_deg : Qj.natDegree = cfg.N := by
          dsimp [Qj]
          rw [add_comm]
          have h1 : Polynomial.X + Polynomial.C (cfgPole cfg j) ≠ 0 :=
            (Polynomial.monic_X_add_C _).ne_zero
          have h2 : (∏ m ∈ Finset.univ.erase j,
              (Polynomial.X - Polynomial.C (cfgPole cfg m))) ≠ 0 :=
            (Polynomial.monic_prod_of_monic _ _ (fun m _ => Polynomial.monic_X_sub_C _)).ne_zero
          rw [Polynomial.natDegree_mul h1 h2, Polynomial.natDegree_X_add_C,
            Polynomial.natDegree_prod _ _ (fun m _ => Polynomial.X_sub_C_ne_zero _)]
          simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
          have := cfg.hN; omega
        rw [← hQj_deg, ← Polynomial.leadingCoeff, hQj_mon.leadingCoeff, mul_one]
      rw [hPH_N, hPi_N, mul_one, neg_add_cancel]
    · have hgt : cfg.N < k := lt_of_le_of_ne hk (Ne.symm hkeq)
      have hPi_deg : Pi_β.natDegree = cfg.N := by
        dsimp [Pi_β]
        rw [Polynomial.natDegree_prod _ _ (fun l _ => Polynomial.X_sub_C_ne_zero _)]
        simp
      have hPH_deg : PH.natDegree ≤ cfg.N := by
        dsimp [PH]
        rw [Polynomial.natDegree_neg]
        refine natDegree_finset_sum_le _ _ cfg.N fun j _ => ?_
        refine (Polynomial.natDegree_mul_le).trans ?_
        have h1 : (Polynomial.C (cfg.mass j : ℂ) * (Polynomial.C (cfgPole cfg j) + Polynomial.X)).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          rw [add_comm]; simp
        have h2 : (∏ m ∈ Finset.univ.erase j,
            (Polynomial.X - Polynomial.C (cfgPole cfg m))).natDegree ≤ cfg.N - 1 := by
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
        have := cfg.hN; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPH_deg hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hPi_deg ▸ hgt), mul_zero, add_zero]
  have hpoly_zero_of_N_roots : ∀ P : Polynomial ℂ,
      (∀ k : ℕ, cfg.N ≤ k → P.coeff k = 0) →
      (∀ l : Fin cfg.N, P.eval (β l) = 0) → P = 0 := by
    intro P hhi hroots
    by_contra hne
    have hdeg_lt : P.natDegree < cfg.N := by
      by_contra hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hne (hhi P.natDegree (not_lt.mp hge))
    have hsub : Finset.univ.image β ⊆ P.roots.toFinset := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact hroots l
    have hcard1 : (Finset.univ.image β).card = cfg.N := by
      rw [Finset.card_image_of_injective _ hβ_inj, Finset.card_fin]
    have hcard2 : (Finset.univ.image β).card ≤ P.natDegree :=
      (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
    omega
  have hPH_eq : PH = -Polynomial.C (t : ℂ) * Pi_β := by
    have h0 := hpoly_zero_of_N_roots (PH + Polynomial.C (t : ℂ) * Pi_β) hPH_coeff_hi (fun l => by
      dsimp [Pi_β]
      rw [Polynomial.eval_add, hPH_roots l, zero_add, Polynomial.eval_mul, Polynomial.eval_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
      simp)
    exact eq_neg_of_add_eq_zero_left h0 |>.trans (by ring)
  have hPH_deriv : ∀ l : Fin cfg.N,
      β l * PH.derivative.eval (β l) =
        -(polyB cfg).eval (β l) * ((atomicSlope cfg (ψ l) : ℝ) : ℂ) := by
    intro l
    let G : ℂ → ℂ := fun w => Complex.exp (Complex.I * w)
    let g : ℝ → ℂ := fun θ => G (θ : ℂ)
    have hGψ : G (ψ l : ℂ) = β l := rfl
    have hG_d : HasDerivAt G (Complex.I * β l) (ψ l : ℂ) := by
      have h1 : HasDerivAt (fun w : ℂ => Complex.I * w) (Complex.I * 1) (ψ l : ℂ) :=
        (hasDerivAt_id (ψ l : ℂ)).const_mul Complex.I
      have hc := h1.cexp
      rw [mul_one, show Complex.exp (Complex.I * (ψ l : ℂ)) = β l from rfl, mul_comm] at hc
      exact hc
    have hLHS_d : HasDerivAt (fun θ : ℝ => PH.eval (g θ))
        (PH.derivative.eval (β l) * (Complex.I * β l)) (ψ l) := by
      have hG_PH : HasDerivAt (fun w : ℂ => PH.eval (G w))
          (PH.derivative.eval (G (ψ l : ℂ)) * (Complex.I * β l)) (ψ l : ℂ) :=
        (PH.hasDerivAt (G (ψ l : ℂ))).comp (ψ l : ℂ) hG_d
      rw [hGψ] at hG_PH
      exact hG_PH.comp_ofReal
    have hRHS_d : HasDerivAt
        (fun θ : ℝ => (polyB cfg).eval (g θ) * (-Complex.I * (atomicPhase cfg θ : ℂ)))
        ((polyB cfg).eval (β l) * (-Complex.I * (atomicSlope cfg (ψ l) : ℂ))) (ψ l) := by
      have hB_d : HasDerivAt (fun θ : ℝ => (polyB cfg).eval (g θ))
          ((polyB cfg).derivative.eval (β l) * (Complex.I * β l)) (ψ l) := by
        have hG_B : HasDerivAt (fun w : ℂ => (polyB cfg).eval (G w))
            ((polyB cfg).derivative.eval (G (ψ l : ℂ)) * (Complex.I * β l)) (ψ l : ℂ) :=
          ((polyB cfg).hasDerivAt (G (ψ l : ℂ))).comp (ψ l : ℂ) hG_d
        rw [hGψ] at hG_B
        exact hG_B.comp_ofReal
      have hph_d : HasDerivAt (fun θ : ℝ => -Complex.I * (atomicPhase cfg θ : ℂ))
          (-Complex.I * (atomicSlope cfg (ψ l) : ℂ)) (ψ l) := by
        have hreal := hasDerivAt_atomicPhase_of_mem_atomOpen cfg l (hψ_mem l)
        have hc : HasDerivAt (fun θ : ℝ => (atomicPhase cfg θ : ℂ)) (atomicSlope cfg (ψ l) : ℂ) (ψ l) :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (ψ l) hreal
        simpa using hc.const_mul (-Complex.I)
      have hmul := hB_d.mul hph_d
      change HasDerivAt (fun θ : ℝ => (polyB cfg).eval (g θ) * (-Complex.I * (atomicPhase cfg θ : ℂ))) _ (ψ l) at hmul
      have hgψ : g (ψ l) = β l := rfl
      rw [hgψ, hψ_zero l, Complex.ofReal_zero, mul_zero, mul_zero, zero_add] at hmul
      exact hmul
    have hopen : IsOpen (atomOpen cfg l) := isOpen_Ioo
    have hev : (fun θ : ℝ => PH.eval (g θ)) =ᶠ[nhds (ψ l)]
        (fun θ : ℝ => (polyB cfg).eval (g θ) * (-Complex.I * (atomicPhase cfg θ : ℂ))) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds (hψ_mem l)) (fun θ hθ => hPH_arc l hθ)
    have heq_d : PH.derivative.eval (β l) * (Complex.I * β l) =
        (polyB cfg).eval (β l) * (-Complex.I * (atomicSlope cfg (ψ l) : ℂ)) :=
      (hLHS_d.congr_of_eventuallyEq hev.symm).unique hRHS_d
    apply mul_left_cancel₀ Complex.I_ne_zero
    calc Complex.I * (β l * PH.derivative.eval (β l))
        = PH.derivative.eval (β l) * (Complex.I * β l) := by ring
      _ = (polyB cfg).eval (β l) * (-Complex.I * (atomicSlope cfg (ψ l) : ℂ)) := heq_d
      _ = Complex.I * (-(polyB cfg).eval (β l) * (atomicSlope cfg (ψ l) : ℂ)) := by ring
  let L_interp : Polynomial ℂ :=
    ∑ l : Fin cfg.N,
      Polynomial.C (((t / atomicSlope cfg (ψ l) : ℝ) : ℂ) * β l) *
        ∏ m ∈ Finset.univ.erase l, (Polynomial.X - Polynomial.C (β m))
  have hdiff_eq : polyB cfg - Pi_β = L_interp := by
    apply sub_eq_zero.mp
    refine hpoly_zero_of_N_roots (polyB cfg - Pi_β - L_interp) ?_ ?_
    · intro k hk
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub]
      have hL_hi : L_interp.coeff k = 0 := by
        have hL_deg : L_interp.natDegree ≤ cfg.N - 1 := by
          dsimp [L_interp]
          refine natDegree_finset_sum_le _ _ (cfg.N - 1) fun l _ => ?_
          refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          simp [Finset.card_erase_of_mem (Finset.mem_univ l)]
        have := cfg.hN
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hL_hi, sub_zero]
      by_cases hkeq : k = cfg.N
      · subst hkeq
        have hB_mon : (polyB cfg).Monic :=
          Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)
        have hPi_mon : Pi_β.Monic :=
          Polynomial.monic_prod_of_monic _ _ (fun l _ => Polynomial.monic_X_sub_C _)
        have hPi_deg : Pi_β.natDegree = cfg.N := by
          dsimp [Pi_β]
          rw [Polynomial.natDegree_prod _ _ (fun l _ => Polynomial.X_sub_C_ne_zero _)]
          simp
        have h1 : (polyB cfg).coeff cfg.N = 1 := by
          rw [← polyB_natDegree cfg]; exact hB_mon.leadingCoeff
        have h2 : Pi_β.coeff cfg.N = 1 := by
          rw [← hPi_deg]; exact hPi_mon.leadingCoeff
        rw [h1, h2, sub_self]
      · have hgt : cfg.N < k := lt_of_le_of_ne hk (Ne.symm hkeq)
        have hPi_deg : Pi_β.natDegree = cfg.N := by
          dsimp [Pi_β]
          rw [Polynomial.natDegree_prod _ _ (fun l _ => Polynomial.X_sub_C_ne_zero _)]
          simp
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((polyB_natDegree cfg) ▸ hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hPi_deg ▸ hgt), sub_self]
    · intro l
      rw [Polynomial.eval_sub, Polynomial.eval_sub]
      have hPi_l : Pi_β.eval (β l) = 0 := by
        dsimp [Pi_β]
        rw [Polynomial.eval_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
        simp
      have hL_l : L_interp.eval (β l) = (polyB cfg).eval (β l) := by
        dsimp [L_interp]
        rw [Polynomial.eval_finsetSum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)]
        have hrest : (∑ l' ∈ Finset.univ.erase l,
            (Polynomial.C (((t / atomicSlope cfg (ψ l') : ℝ) : ℂ) * β l') *
              ∏ m ∈ Finset.univ.erase l', (Polynomial.X - Polynomial.C (β m))).eval (β l)) = 0 := by
          refine Finset.sum_eq_zero fun l' hl' => ?_
          have hll' : l ∈ Finset.univ.erase l' :=
            Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hl').symm, Finset.mem_univ l⟩
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
          rw [← Finset.mul_prod_erase (Finset.univ.erase l') _ hll']
          simp
        rw [hrest, add_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        have hPi_der : Pi_β.derivative.eval (β l) = ∏ m ∈ Finset.univ.erase l, (β l - β m) := by
          simpa [Pi_β] using derivative_prod_X_sub_C Finset.univ β l (Finset.mem_univ l)
        have hPH_der_l : PH.derivative.eval (β l) = -(t : ℂ) * ∏ m ∈ Finset.univ.erase l, (β l - β m) := by
          rw [hPH_eq, neg_mul, Polynomial.derivative_neg, Polynomial.derivative_C_mul,
            Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C, hPi_der, neg_mul]
        have hprod_eq : ∏ m ∈ Finset.univ.erase l, ((Polynomial.X - Polynomial.C (β m)).eval (β l)) =
            ∏ m ∈ Finset.univ.erase l, (β l - β m) :=
          Finset.prod_congr rfl fun m _ => by simp
        rw [hprod_eq]
        have hd_id := hPH_deriv l
        rw [hPH_der_l] at hd_id
        have hsl_pos : 0 < atomicSlope cfg (ψ l) := atomicSlope_pos_of_mem_atomOpen cfg l (hψ_mem l)
        have hsl_ne : ((atomicSlope cfg (ψ l) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsl_pos.ne'
        push_cast
        apply mul_right_cancel₀ hsl_ne
        calc ((t : ℂ) / (atomicSlope cfg (ψ l) : ℂ) * β l * ∏ m ∈ Finset.univ.erase l, (β l - β m)) *
              (atomicSlope cfg (ψ l) : ℂ)
            = - (β l * (-(t : ℂ) * ∏ m ∈ Finset.univ.erase l, (β l - β m))) := by
              field_simp [hsl_ne]
          _ = - (-(polyB cfg).eval (β l) * (atomicSlope cfg (ψ l) : ℂ)) := by rw [hd_id]
          _ = (polyB cfg).eval (β l) * (atomicSlope cfg (ψ l) : ℂ) := by ring
      rw [hPi_l, sub_zero, hL_l, sub_self]
  have hev0 := congrArg (Polynomial.eval 0) hdiff_eq
  rw [Polynomial.eval_sub] at hev0
  have hPi0_norm : ‖Pi_β.eval 0‖ = 1 := by
    dsimp [Pi_β]; rw [Polynomial.eval_prod, norm_prod]
    exact Finset.prod_eq_one fun l _ => by simp [hβ_norm l]
  have hL0 : L_interp.eval 0 =
      -Pi_β.eval 0 * ((∑ l : Fin cfg.N, t / atomicSlope cfg (ψ l) : ℝ) : ℂ) := by
    dsimp [L_interp, Pi_β]
    rw [Polynomial.eval_finsetSum, Polynomial.eval_prod, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, zero_sub]
    have hsplit : ∏ x : Fin cfg.N, -β x = (-β l) * ∏ m ∈ Finset.univ.erase l, -β m :=
      (Finset.mul_prod_erase Finset.univ (fun x => -β x) (Finset.mem_univ l)).symm
    rw [hsplit]
    have hbl_ne : β l ≠ 0 := hβ_ne l
    field_simp [hbl_ne]
  have hB0_eq : (polyB cfg).eval 0 =
      Pi_β.eval 0 * ((1 - ∑ l : Fin cfg.N, t / atomicSlope cfg (ψ l) : ℝ) : ℂ) := by
    have h1 : (polyB cfg).eval 0 = Pi_β.eval 0 + L_interp.eval 0 := eq_add_of_sub_eq' hev0
    rw [h1, hL0]
    push_cast; ring
  have hnorm_eq := congrArg norm hB0_eq
  rw [norm_polyB_eval_zero, norm_mul, hPi0_norm, one_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm_eq
  have hsum_pos : 0 < ∑ l : Fin cfg.N, t / atomicSlope cfg (ψ l) :=
    Finset.sum_pos (fun l _ => div_pos ht_pos (atomicSlope_pos_of_mem_atomOpen cfg l (hψ_mem l)))
      ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one cfg.hN⟩, Finset.mem_univ _⟩
  rcases eq_or_eq_neg_of_abs_eq hnorm_eq.symm with hpos1 | hneg1
  · linarith
  · linarith

/-- **Xie Lemma 2.3 (`n = 8`)**: every extremal `AtomicConfig` has `(8 : ℝ) / cfg.N ≤ ∑ j, cfg.mass j`. -/
theorem extremizer_total_mass_ge_eight_div_N
    (cfg : AtomicConfig) (hN_le8 : cfg.N ≤ 8) {M₈ : ℝ}
    (htc8 : taylorCoeff (atomicInner cfg) 8 = (M₈ : ℂ))
    (hkkt_nonneg : ∀ w : ℂ, ‖w‖ = 1 → 0 ≤ (kktPoly (atomicInner cfg) w).re)
    (hkkt_zero : ∀ j : Fin cfg.N, (kktPoly (atomicInner cfg) (cfgAtom cfg j)).re = 0) :
    (8 : ℝ) / cfg.N ≤ ∑ j : Fin cfg.N, cfg.mass j := by
  let ψ : Fin cfg.N → ℝ := fun l => (exists_zero_atomicPhase_atomOpen cfg l).choose
  have hψ_mem : ∀ l : Fin cfg.N, ψ l ∈ atomOpen cfg l :=
    fun l => (exists_zero_atomicPhase_atomOpen cfg l).choose_spec.1
  have hψ_zero : ∀ l : Fin cfg.N, atomicPhase cfg (ψ l) = 0 :=
    fun l => (exists_zero_atomicPhase_atomOpen cfg l).choose_spec.2
  have hsum2 := reciprocal_atomicSlope_sum_eq_two cfg ψ hψ_mem hψ_zero
  let t : ℝ := ∑ j : Fin cfg.N, cfg.mass j
  have ht_pos : 0 < t := Finset.sum_pos (fun j _ => cfg.hmass j)
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one cfg.hN⟩, Finset.mem_univ _⟩
  have hterm_le : ∀ l : Fin cfg.N, t / atomicSlope cfg (ψ l) ≤ t / 4 := by
    intro l
    have hge4 := extremizer_atomicSlope_ge_four cfg hN_le8 htc8 hkkt_nonneg hkkt_zero l (hψ_mem l)
    exact div_le_div_of_nonneg_left ht_pos.le (by norm_num : (0 : ℝ) < 4) hge4
  have h2_le : (2 : ℝ) ≤ (cfg.N : ℝ) * (t / 4) := by
    calc (2 : ℝ) = ∑ l : Fin cfg.N, t / atomicSlope cfg (ψ l) := hsum2.symm
      _ ≤ ∑ _l : Fin cfg.N, t / 4 := Finset.sum_le_sum (fun l _ => hterm_le l)
      _ = (cfg.N : ℝ) * (t / 4) := by simp
  have hN_pos : (0 : ℝ) < cfg.N := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one cfg.hN)
  rw [div_le_iff₀ hN_pos]
  linarith

/-! ## Exclusion of full support `cfg.N = 8` via the Lei–Zhang / Agler–McCarthy entropy theorem -/

/-- **Xie Lemma 3.1 + Corollary 3.2 (`n = 8`)**: an extremal `AtomicConfig` with `M₈ > 2 / e`
cannot have `cfg.N = 8`. -/
theorem extremizer_N_eq_eight_impossible
    (cfg : AtomicConfig) (hN8 : cfg.N = 8) {M₈ : ℝ}
    (hgt : 2 / Real.exp 1 < M₈)
    (htc8 : taylorCoeff (atomicInner cfg) 8 = (M₈ : ℂ))
    (hkkt_nonneg : ∀ w : ℂ, ‖w‖ = 1 → 0 ≤ (kktPoly (atomicInner cfg) w).re)
    (hkkt_zero : ∀ j : Fin cfg.N, (kktPoly (atomicInner cfg) (cfgAtom cfg j)).re = 0) :
    False := by
  have hR_real : ∀ z : ℂ, ‖z‖ = 1 → ∃ x : ℝ, 0 ≤ x ∧ (polyR cfg).eval z = (x : ℂ) * z ^ 8 := by
    intro z hz
    refine ⟨(kktPoly (atomicInner cfg) (conj z)).re, ?_, polyR_eval_unit_circle cfg htc8 hz⟩
    exact hkkt_nonneg (conj z) (by simpa using hz)
  have hdouble : ∀ j : Fin cfg.N, (Polynomial.X - Polynomial.C (cfgPole cfg j)) ^ 2 ∣ polyR cfg := by
    intro j
    refine unit_circle_double_root_of_nonneg 8 (polyR cfg) hR_real (norm_cfgPole cfg j) ?_
    rw [polyR_eval_unit_circle cfg htc8 (norm_cfgPole cfg j), conj_cfgPole, hkkt_zero j]
    simp
  have hB2_dvd : (polyB cfg) ^ 2 ∣ polyR cfg := by
    have h1 : (polyB cfg) ^ 2 =
        ∏ j ∈ (Finset.univ : Finset (Fin cfg.N)), (Polynomial.X - Polynomial.C (cfgPole cfg j)) ^ 2 := by
      unfold polyB; rw [Finset.prod_pow]
    rw [h1]
    exact prod_sq_dvd_of_pointwise Finset.univ (cfgPole cfg) (cfgPole_injective cfg)
      (polyR cfg) (fun j _ => hdouble j)
  obtain ⟨W, hW⟩ := hB2_dvd
  have hB2_deg : ((polyB cfg) ^ 2).natDegree = 16 := by
    rw [Polynomial.natDegree_pow, polyB_natDegree, hN8]
  have hR_ne : polyR cfg ≠ 0 := by
    intro h0
    have hc0 := polyR_coeff_le_eight cfg (Nat.zero_le 8)
    rw [h0, Polynomial.coeff_zero, taylorCoeff_zero] at hc0
    exact Complex.exp_ne_zero _ hc0.symm
  have hW_ne : W ≠ 0 := by intro h0; rw [h0, mul_zero] at hW; exact hR_ne hW
  have hB2_ne : (polyB cfg) ^ 2 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hW; exact hR_ne hW
  have hW_deg0 : W.natDegree = 0 := by
    have h1 : (polyR cfg).natDegree = 16 + W.natDegree := by
      rw [hW, Polynomial.natDegree_mul hB2_ne hW_ne, hB2_deg]
    have h2 := polyR_natDegree_le cfg
    omega
  obtain ⟨cW, rfl⟩ := Polynomial.natDegree_eq_zero.mp hW_deg0
  let α : Fin 8 → ℂ := fun i => cfgAtom cfg (Fin.cast hN8.symm i)
  let lam : Fin 8 → ℝ := fun i => cfg.mass (Fin.cast hN8.symm i)
  let t : ℝ := ∑ i : Fin 8, lam i
  have ht_eq : ∑ j : Fin cfg.N, cfg.mass j = t := by
    dsimp [t, lam]
    refine Finset.sum_bij (fun j _ => Fin.cast hN8 j) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by ext; simpa using congrArg Fin.val h)
      (fun b _ => ⟨Fin.cast hN8.symm b, Finset.mem_univ _, by ext; simp⟩)
      (fun j _ => by simp)
  have hα_inj : Function.Injective α := by
    intro i1 i2 heq
    have h := cfgAtom_injective cfg heq
    ext; simpa using congrArg Fin.val h
  have hα_norm : ∀ i : Fin 8, ‖α i‖ = 1 := fun i => norm_cfgAtom cfg _
  let polyB1 : Polynomial ℂ := ∏ i : Fin 8, (1 - Polynomial.C (α i) * Polynomial.X)
  have hB1_eval : ∀ z : ℂ, polyB1.eval z = bFun α z := by
    intro z
    dsimp [polyB1, bFun]
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun i _ => by simp
  have hB_rel : polyB cfg = Polynomial.C (∏ i : Fin 8, (-cfgPole cfg (Fin.cast hN8.symm i))) * polyB1 := by
    apply poly_eq_of_eval_unit_circle
    intro z _
    unfold polyB
    dsimp [polyB1]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_prod,
      ← Finset.prod_mul_distrib]
    have hreindex : ∏ j : Fin cfg.N, (Polynomial.X - Polynomial.C (cfgPole cfg j)).eval z =
        ∏ i : Fin 8, (z - cfgPole cfg (Fin.cast hN8.symm i)) := by
      refine Finset.prod_bij (fun j _ => Fin.cast hN8 j) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by ext; simpa using congrArg Fin.val h)
        (fun b _ => ⟨Fin.cast hN8.symm b, Finset.mem_univ _, by ext; simp⟩)
        (fun j _ => by simp)
    rw [hreindex]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    dsimp [α]
    have h1 := cfgAtom_mul_cfgPole cfg (Fin.cast hN8.symm i)
    calc z - cfgPole cfg (Fin.cast hN8.symm i)
        = -cfgPole cfg (Fin.cast hN8.symm i) *
            (1 - cfgAtom cfg (Fin.cast hN8.symm i) * z) +
            z * (1 - cfgAtom cfg (Fin.cast hN8.symm i) * cfgPole cfg (Fin.cast hN8.symm i)) := by ring
      _ = -cfgPole cfg (Fin.cast hN8.symm i) * (1 - cfgAtom cfg (Fin.cast hN8.symm i) * z) := by
            rw [h1, sub_self, mul_zero, add_zero]
  have hR_eq_B1 : polyR cfg = Polynomial.C ((Real.exp (-t) : ℝ) : ℂ) * polyB1 ^ 2 := by
    have h1 : polyR cfg =
        Polynomial.C ((∏ i : Fin 8, (-cfgPole cfg (Fin.cast hN8.symm i))) ^ 2 * cW) * polyB1 ^ 2 := by
      rw [hW, hB_rel, mul_pow, ← Polynomial.C_pow]
      calc Polynomial.C ((∏ i : Fin 8, (-cfgPole cfg (Fin.cast hN8.symm i))) ^ 2) * polyB1 ^ 2 *
            Polynomial.C cW
          = (Polynomial.C ((∏ i : Fin 8, (-cfgPole cfg (Fin.cast hN8.symm i))) ^ 2) * Polynomial.C cW) *
              polyB1 ^ 2 := by ring
        _ = Polynomial.C ((∏ i : Fin 8, (-cfgPole cfg (Fin.cast hN8.symm i))) ^ 2 * cW) * polyB1 ^ 2 := by
              rw [Polynomial.C_mul]
    have hev0 := congrArg (Polynomial.eval 0) h1
    have hR0 : (polyR cfg).eval 0 = ((Real.exp (-t) : ℝ) : ℂ) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, polyR_coeff_le_eight cfg (Nat.zero_le 8),
        taylorCoeff_zero]
      unfold atomicInner
      have hp0 : atomicHerglotz cfg 0 = (t : ℂ) := by
        rw [atomicHerglotz_eq_sum_cfgAtom, ← ht_eq]
        simp [Complex.ofReal_sum]
      rw [hp0, ← Complex.ofReal_neg, Complex.ofReal_exp]
    have hB1_0 : polyB1.eval 0 = 1 := by rw [hB1_eval 0, bFun]; simp
    rw [hR0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hB1_0, one_pow, mul_one] at hev0
    rw [h1, ← hev0]
  have hB1_sum : polyB1 = ∑ k ∈ Finset.range 9, Polynomial.C (bCoeff α k) * Polynomial.X ^ k := by
    apply poly_eq_of_eval_unit_circle
    intro z _
    rw [hB1_eval z, bFun_eq_sum_bCoeff α z, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => by simp
  have hb_symm : ∀ k ≤ 8, bCoeff α (8 - k) = bCoeff α 8 * conj (bCoeff α k) := by
    have hpoly_symm : polyB1 =
        Polynomial.C (bCoeff α 8) *
          ∑ k ∈ Finset.range 9, Polynomial.C (conj (bCoeff α (8 - k))) * Polynomial.X ^ k := by
      apply poly_eq_of_eval_unit_circle
      intro z hz
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
      have hz_inv : conj z = z⁻¹ := conj_eq_inv_of_norm_eq_one hz
      rw [hB1_eval z, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum, bCoeff_top α]
      have hconj_sum : (∑ k ∈ Finset.range 9,
          (Polynomial.C (conj (bCoeff α (8 - k))) * Polynomial.X ^ k).eval z) =
          z ^ 8 * conj (bFun α z) := by
        rw [bFun_eq_sum_bCoeff α z, map_sum, sum_range_nine, sum_range_nine]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          map_mul, map_pow, hz_inv]
        field_simp [hz_ne]
        ring
      rw [hconj_sum]
      unfold bFun
      rw [map_prod, show z ^ 8 = ∏ _i : Fin 8, z by simp, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hαi_inv : conj (α i) = (α i)⁻¹ := conj_eq_inv_of_norm_eq_one (hα_norm i)
      have hαi_ne : α i ≠ 0 := norm_ne_zero_iff.mp (by rw [hα_norm i]; exact one_ne_zero)
      rw [map_sub, map_one, map_mul, hαi_inv, hz_inv]
      field_simp [hαi_ne, hz_ne]
      ring
    intro k hk
    have hc := congrArg (fun p : Polynomial ℂ => p.coeff (8 - k)) hpoly_symm
    rw [hB1_sum] at hc
    simp only [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero] at hc
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq] at hc
    have hlt9 : 8 - k < 9 := by omega
    simpa [hlt9, show 8 - (8 - k) = k by omega] using hc
  have hbn_norm : ‖bCoeff α 8‖ = 1 := by
    rw [bCoeff_top α, norm_prod]
    exact Finset.prod_eq_one fun i _ => by simp [hα_norm i]
  have hbn : bCoeff α 8 = 1 := by
    have hc8 := congrArg (fun p : Polynomial ℂ => p.coeff 8) hR_eq_B1
    rw [polyR_coeff_le_eight cfg (le_refl 8), htc8, Polynomial.coeff_C_mul,
      sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc8
    have hB1_c : ∀ m ≤ 8, polyB1.coeff m = bCoeff α m := by
      intro m hm
      rw [hB1_sum, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp [Nat.lt_succ_of_le hm]
    have hmid : (∑ m ∈ Finset.range 9, polyB1.coeff m * polyB1.coeff (8 - m)) =
        bCoeff α 8 * ((∑ m ∈ Finset.range 9, ‖bCoeff α m‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm8 : m ≤ 8 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [hB1_c m hm8, hB1_c (8 - m) (by omega), hb_symm m hm8]
      calc bCoeff α m * (bCoeff α 8 * conj (bCoeff α m))
          = bCoeff α 8 * (bCoeff α m * conj (bCoeff α m)) := by ring
        _ = bCoeff α 8 * ((‖bCoeff α m‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmid] at hc8
    let A : ℝ := ∑ m ∈ Finset.range 9, ‖bCoeff α m‖ ^ 2
    have hA_pos : 0 < A := by
      dsimp [A]
      rw [Finset.sum_range_succ']
      have h0 : ‖bCoeff α 0‖ ^ 2 = 1 := by rw [bCoeff_zero]; norm_num
      have hrest : 0 ≤ ∑ k ∈ Finset.range 8, ‖bCoeff α (k + 1)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
    have hM_pos : 0 < M₈ := lt_trans (by positivity : (0 : ℝ) < 2 / Real.exp 1) hgt
    have hbn_eq : bCoeff α 8 = ((M₈ / (Real.exp (-t) * A) : ℝ) : ℂ) := by
      have hne : ((Real.exp (-t) * A : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_pos hexp_pos hA_pos).ne'
      apply mul_left_cancel₀ hne
      calc ((Real.exp (-t) * A : ℝ) : ℂ) * bCoeff α 8
          = ((Real.exp (-t) : ℝ) : ℂ) * (bCoeff α 8 * (A : ℂ)) := by push_cast; ring
        _ = (M₈ : ℂ) := hc8.symm
        _ = ((Real.exp (-t) * A : ℝ) : ℂ) * ((M₈ / (Real.exp (-t) * A) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, mul_div_cancel₀ _ (mul_pos hexp_pos hA_pos).ne']
    have hnorm1 := congrArg norm hbn_eq
    rw [hbn_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hM_pos (mul_pos hexp_pos hA_pos))] at hnorm1
    rw [hbn_eq, ← hnorm1, Complex.ofReal_one]
  have hinner_eq : atomicInner cfg =
      fun z => Complex.exp (-(∑ i : Fin 8, (lam i : ℂ) * ((1 + α i * z) / (1 - α i * z)))) := by
    funext z
    unfold atomicInner
    rw [atomicHerglotz_eq_sum_cfgAtom]
    congr 2
    refine Finset.sum_bij (fun j _ => Fin.cast hN8 j) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by ext; simpa using congrArg Fin.val h)
      (fun b _ => ⟨Fin.cast hN8.symm b, Finset.mem_univ _, by ext; simp⟩)
      (fun j _ => by simp [lam, α])
  have hmatch : ∀ k ≤ 8,
      taylorCoeff (fun z => Complex.exp (-(∑ i : Fin 8, (lam i : ℂ) * ((1 + α i * z) / (1 - α i * z))))) k =
        taylorCoeff (fun z => ((Real.exp (-t) : ℝ) : ℂ) * (bFun α z) ^ 2) k := by
    intro k hk
    rw [← hinner_eq, ← polyR_coeff_le_eight cfg hk]
    have hpoly_sq : (fun z : ℂ => ((Real.exp (-t) : ℝ) : ℂ) * (bFun α z) ^ 2) =
        fun z => ∑ m ∈ Finset.range (16 + 1), (polyR cfg).coeff m * z ^ m := by
      funext z
      rw [← hB1_eval z, ← Polynomial.eval_pow, ← Polynomial.eval_C (a := ((Real.exp (-t) : ℝ) : ℂ)),
        ← Polynomial.eval_mul, ← hR_eq_B1,
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (polyR_natDegree_le cfg))]
    have hk16 : k ≤ 16 := by omega
    rw [hpoly_sq, taylorCoeff_poly_sum _ 16 k]
    simp [hk16]
  have hentropy := simple_root_entropy_eight_le_two_div_e α hα_inj hα_norm hbn lam
    (fun i => (cfg.hmass _).le) hmatch
  rw [← hinner_eq, htc8, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (lt_trans (by positivity) hgt)] at hentropy
  linarith

/-! ## Master reduction of `KrzyzEighthBoundProp` to deficient support `3 ≤ N ≤ 7` -/

/-- **Master Reduction to Deficient Support (`3 ≤ N ≤ 7`)**:
if every `AtomicConfig` with `3 ≤ cfg.N ≤ 7`, individual masses `1 / 8 ≤ cfg.mass j`, and total mass
`8 / cfg.N ≤ ∑ j, cfg.mass j < 7 / 2` satisfies `‖taylorCoeff (atomicInner cfg) 8‖ ≤ 2 / Real.exp 1`,
then Krzyż's Conjecture for `n = 8` (`KrzyzEighthBoundProp`) holds unconditionally. -/
theorem krzyz_eighth_of_deficient_support_bound
    (hdeficient :
      ∀ cfg : AtomicConfig,
        3 ≤ cfg.N →
        cfg.N ≤ 7 →
        (∀ j : Fin cfg.N, (1 / 8 : ℝ) ≤ cfg.mass j) →
        (8 : ℝ) / cfg.N ≤ (∑ j : Fin cfg.N, cfg.mass j) →
        (∑ j : Fin cfg.N, cfg.mass j) < 7 / 2 →
          ‖taylorCoeff (atomicInner cfg) 8‖ ≤ 2 / Real.exp 1) :
    KrzyzEighthBoundProp := by
  rcases exists_extremal_atomicConfig_or_proved with hproved |
    ⟨cfg, M₈, hN_le8, hgt, _hall, _ht_lt8, htc8, hkkt_nonneg, hkkt_zero⟩
  · exact hproved
  · exfalso
    have hM_pos : 0 < M₈ := lt_trans (by positivity : (0 : ℝ) < 2 / Real.exp 1) hgt
    have hnorm_M : ‖taylorCoeff (atomicInner cfg) 8‖ = M₈ := by
      rw [htc8, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos]
    let t : ℝ := ∑ j : Fin cfg.N, cfg.mass j
    by_cases ht_ge : (7 / 2 : ℝ) ≤ t
    · have hp0 : atomicHerglotz cfg 0 = (t : ℂ) := by
        rw [atomicHerglotz_eq_sum_cfgAtom]
        simp [t, Complex.ofReal_sum]
      have hlt := herglotz_exp_eighth_lt_two_div_e_of_ge_seven_halves ht_ge
        (differentiableOn_atomicHerglotz_ball cfg) hp0 (atomicHerglotz_re_pos cfg)
      change ‖taylorCoeff (atomicInner cfg) 8‖ < 2 / Real.exp 1 at hlt
      rw [hnorm_M] at hlt
      linarith
    · push Not at ht_ge
      by_cases hN8 : cfg.N = 8
      · exact extremizer_N_eq_eight_impossible cfg hN8 hgt htc8 hkkt_nonneg hkkt_zero
      · have hN_le7 : cfg.N ≤ 7 := by omega
        have hmass_ge := extremizer_mass_ge_one_eighth cfg hN_le8 htc8 hkkt_nonneg hkkt_zero
        have htot_ge := extremizer_total_mass_ge_eight_div_N cfg hN_le8 htc8 hkkt_nonneg hkkt_zero
        have hN_ge3 : 3 ≤ cfg.N := by
          by_contra hlt3
          have hle2 : cfg.N ≤ 2 := by omega
          have hN_pos : (0 : ℝ) < cfg.N :=
            Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one cfg.hN)
          have h1 : (8 : ℝ) ≤ t * cfg.N := (div_le_iff₀ hN_pos).mp htot_ge
          have h2 : (cfg.N : ℝ) ≤ 2 := by exact_mod_cast hle2
          have ht_pos : 0 < t := lt_of_lt_of_le (div_pos (by norm_num) hN_pos) htot_ge
          nlinarith
        have hle := hdeficient cfg hN_ge3 hN_le7 hmass_ge htot_ge ht_ge
        rw [hnorm_M] at hle
        linarith

end TruthMines.Results.KrzyzEighthExact
