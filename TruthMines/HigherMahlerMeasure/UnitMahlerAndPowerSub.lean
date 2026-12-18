import TruthMines.HigherMahlerMeasure.NonReciprocalLowerBound

/-!
# Symmetry Invariances, the `M(P) = 1` Universal Lower Bound, and Quadratic Golden Classification

This module establishes three foundational components for determining the exact minimum of the
2-higher Mahler measure `m_2(P)` over non-monomial integer polynomials `P : ℤ[X]` (Remark 17 of
M. N. Lalín and K. Sinha, *Ramanujan J.* **26** (2011), 257–294, DOI
`10.1007/s11139-010-9278-6`):

1. **Circle symmetry invariances (`higherMahlerMeasure_neg`, `higherMahlerMeasure_comp_neg_X`,
   `higherMahlerMeasure_reverse`, `higherMahlerMeasure_comp_X_pow`)**: for every `r : ℕ`, `p : ℂ[X]`,
   and `1 ≤ k`, `m_r(-p) = m_r(p)`, `m_r(p(-X)) = m_r(p)`, `m_r(p.reverse) = m_r(p)`, and
   `m_r(p(X^k)) = m_r(p)`, with corresponding `ℤ[X]` corollaries and exact evaluation on the
   infinite family `± X^m (X^{2k} ± X^k - 1)`.
2. **Universal `1 / 2` lower bound for unit Mahler measure (`half_le_intHigherMahlerMeasure_two_of_mahlerMeasure_eq_one`)**:
   via the first-nonzero-mode Newton–Girard identity on `outerPoly`, every non-monomial integer
   polynomial `P : ℤ[X]` with `(P.map (Int.castRingHom ℂ)).mahlerMeasure = 1` satisfies
   `1 / 2 ≤ intHigherMahlerMeasure 2 P`, and hence strictly exceeds `m_2(X^2 - X - 1)`, covering all
   products of cyclotomic polynomials without invoking Kronecker's theorem.
3. **Complete classification of integer quadratics (`intHigherMahlerMeasure_two_quadratic_ge`,
   `intHigherMahlerMeasure_two_quadratic_eq_iff`)**: every integer quadratic `Q : ℤ[X]` with
   `Q.natDegree = 2` and `Q.coeff 0 ≠ 0` satisfies `m_2(X^2 - X - 1) ≤ m_2(Q)`, with equality if
   and only if `Q ∈ {X^2 - X - 1, X^2 + X - 1, -(X^2 - X - 1), -(X^2 + X - 1)}`.
-/

set_option autoImplicit false

namespace TruthMines.HigherMahlerMeasure

open Polynomial Real Finset MeasureTheory

/-! ## Section 1: Circle symmetry invariances (`-P`, `P(-X)`, `P.reverse`, `P(X^k)`) -/

private lemma circleMap_zero_one_periodic :
    Function.Periodic (circleMap (0 : ℂ) 1) (2 * Real.pi) := by
  intro θ
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
  push_cast
  rw [add_mul, Complex.exp_add]
  have h2pi : Complex.exp (2 * (Real.pi : ℂ) * Complex.I) = 1 := by
    simpa [mul_assoc] using Complex.exp_two_pi_mul_I
  rw [h2pi, mul_one]

private lemma periodic_log_eval_pow (r : ℕ) (p : ℂ[X]) :
    Function.Periodic (fun θ : ℝ ↦ (Real.log ‖p.eval (circleMap 0 1 θ)‖) ^ r) (2 * Real.pi) := by
  intro θ
  dsimp
  rw [circleMap_zero_one_periodic θ]

@[simp]
theorem higherMahlerMeasure_neg (r : ℕ) (p : ℂ[X]) :
    higherMahlerMeasure r (-p) = higherMahlerMeasure r p := by
  simp [higherMahlerMeasure]

@[simp]
theorem intHigherMahlerMeasure_neg (r : ℕ) (P : ℤ[X]) :
    intHigherMahlerMeasure r (-P) = intHigherMahlerMeasure r P := by
  simp [intHigherMahlerMeasure]

theorem higherMahlerMeasure_comp_neg_X (r : ℕ) (p : ℂ[X]) :
    higherMahlerMeasure r (p.comp (-X)) = higherMahlerMeasure r p := by
  let g : ℝ → ℝ := fun θ ↦ (Real.log ‖p.eval (circleMap 0 1 θ)‖) ^ r
  have hg_per : Function.Periodic g (2 * Real.pi) := periodic_log_eval_pow r p
  have hmap_neg : ∀ θ : ℝ, -circleMap (0 : ℂ) 1 θ = circleMap (0 : ℂ) 1 (θ + Real.pi) := by
    intro θ
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [higherMahlerMeasure, higherMahlerMeasure, Real.circleAverage_def, Real.circleAverage_def]
  congr 1
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Real.log ‖(p.comp (-X)).eval (circleMap 0 1 θ)‖) ^ r) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + Real.pi) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp [g]
    rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, hmap_neg θ]
  rw [hcongr, intervalIntegral.integral_comp_add_right g Real.pi,
    add_comm (2 * Real.pi) Real.pi]
  have hper := hg_per.intervalIntegral_add_eq Real.pi 0
  simpa [zero_add] using hper

theorem intHigherMahlerMeasure_comp_neg_X (r : ℕ) (P : ℤ[X]) :
    intHigherMahlerMeasure r (P.comp (-X)) = intHigherMahlerMeasure r P := by
  rw [intHigherMahlerMeasure, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X,
    higherMahlerMeasure_comp_neg_X, intHigherMahlerMeasure]

private lemma norm_eval_reflect_circleMap {N : ℕ} {p : ℂ[X]} (hdeg : p.natDegree ≤ N) (θ : ℝ) :
    ‖(reflect N p).eval (circleMap 0 1 θ)‖ = ‖p.eval (circleMap 0 1 (-θ))‖ := by
  set z : ℂ := circleMap 0 1 θ
  have hz_norm : ‖z‖ = 1 := by simp [z]
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_norm
  have hz_inv : z⁻¹ = circleMap 0 1 (-θ) := by
    dsimp [z, circleMap]
    simp only [zero_add, one_mul, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
  have hsum_ref : ∀ s : Finset ℕ, (∀ i ∈ s, i ≤ N) →
      (reflect N (∑ i ∈ s, C (p.coeff i) * X ^ i)).eval z =
        z ^ N * (∑ i ∈ s, C (p.coeff i) * X ^ i).eval (z⁻¹) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih =>
        intro hle
        have hi : i ≤ N := hle i (Finset.mem_cons_self i s)
        have hs : ∀ j ∈ s, j ≤ N := fun j hj ↦ hle j (Finset.mem_cons_of_mem hj)
        rw [Finset.sum_cons, reflect_add, eval_add, eval_add, mul_add, ih hs]
        congr 1
        rw [reflect_C_mul_X_pow, revAt_le hi, eval_mul, eval_C, eval_pow, eval_X,
          eval_mul, eval_C, eval_pow, eval_X]
        have h1 : z ^ (N - i) * z ^ i = z ^ N := by rw [← pow_add, Nat.sub_add_cancel hi]
        have h2 : (z⁻¹) ^ i * z ^ i = 1 := by rw [← mul_pow, inv_mul_cancel₀ hz_ne, one_pow]
        calc
          p.coeff i * z ^ (N - i) = p.coeff i * (z ^ (N - i) * 1) := by ring
          _ = p.coeff i * (z ^ (N - i) * ((z⁻¹) ^ i * z ^ i)) := by rw [h2]
          _ = p.coeff i * ((z ^ (N - i) * z ^ i) * (z⁻¹) ^ i) := by ring
          _ = z ^ N * (p.coeff i * (z⁻¹) ^ i) := by rw [h1]; ring
  have href_eval : (reflect N p).eval z = z ^ N * p.eval (z⁻¹) := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    conv_rhs => rw [p.as_sum_support_C_mul_X_pow]
    exact hsum_ref p.support fun i hi ↦ (Polynomial.le_natDegree_of_mem_supp i hi).trans hdeg
  rw [href_eval, norm_mul, norm_pow, hz_norm, one_pow, one_mul, hz_inv]

theorem higherMahlerMeasure_reverse (r : ℕ) (p : ℂ[X]) :
    higherMahlerMeasure r p.reverse = higherMahlerMeasure r p := by
  let g : ℝ → ℝ := fun θ ↦ (Real.log ‖p.eval (circleMap 0 1 θ)‖) ^ r
  have hg_per : Function.Periodic g (2 * Real.pi) := periodic_log_eval_pow r p
  rw [higherMahlerMeasure, higherMahlerMeasure, Real.circleAverage_def, Real.circleAverage_def]
  congr 1
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Real.log ‖p.reverse.eval (circleMap 0 1 θ)‖) ^ r) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (-θ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp [g, Polynomial.reverse]
    rw [norm_eval_reflect_circleMap le_rfl θ]
  rw [hcongr, intervalIntegral.integral_comp_neg g, neg_zero]
  have hper := hg_per.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  simpa [neg_add_cancel, zero_add] using hper

theorem intHigherMahlerMeasure_reverse (r : ℕ) (P : ℤ[X]) :
    intHigherMahlerMeasure r P.reverse = intHigherMahlerMeasure r P := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  have hrev_map : (P.reverse).map (Int.castRingHom ℂ) = (P.map (Int.castRingHom ℂ)).reverse := by
    ext m
    simp [Polynomial.coeff_reverse, Polynomial.natDegree_map_eq_of_injective hinj]
  rw [intHigherMahlerMeasure, hrev_map, higherMahlerMeasure_reverse, intHigherMahlerMeasure]

private lemma intervalIntegral_periodic_nat_mul {g : ℝ → ℝ}
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b) (k : ℕ) :
    (∫ u in (0 : ℝ)..((k : ℝ) * (2 * Real.pi)), g u) =
      (k : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), g u := by
  induction k with
  | zero => simp
  | succ m ih =>
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hg_int 0 ((m : ℝ) * (2 * Real.pi)))
        (hg_int ((m : ℝ) * (2 * Real.pi)) (((m + 1 : ℕ) : ℝ) * (2 * Real.pi)))).symm
      rw [hsplit, ih]
      have hend : ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (m : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
        push_cast; ring
      rw [hend]
      have hper := hg_per.intervalIntegral_add_eq ((m : ℝ) * (2 * Real.pi)) 0
      rw [zero_add] at hper
      rw [hper]
      push_cast
      ring

theorem higherMahlerMeasure_comp_X_pow (r : ℕ) (p : ℂ[X]) {k : ℕ} (hk : 1 ≤ k) :
    higherMahlerMeasure r (p.comp (X ^ k)) = higherMahlerMeasure r p := by
  let g : ℝ → ℝ := fun θ ↦ (Real.log ‖p.eval (circleMap 0 1 θ)‖) ^ r
  have hg_per : Function.Periodic g (2 * Real.pi) := periodic_log_eval_pow r p
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := by
    intro a b
    have hg0 : IntervalIntegrable g volume 0 (0 + 2 * Real.pi) := by
      simpa [g, zero_add] using intervalIntegrable_higherMahlerMeasure r p
    exact (hg_per.intervalIntegrable Real.two_pi_pos.ne' hg0) a b
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hpow_map : ∀ θ : ℝ, (circleMap (0 : ℂ) 1 θ) ^ k = circleMap (0 : ℂ) 1 ((k : ℝ) * θ) := by
    intro θ
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [higherMahlerMeasure, higherMahlerMeasure, Real.circleAverage_def, Real.circleAverage_def]
  congr 1
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Real.log ‖(p.comp (X ^ k)).eval (circleMap 0 1 θ)‖) ^ r) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g ((k : ℝ) * θ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp [g]
    rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, hpow_map θ]
  rw [hcongr, intervalIntegral.integral_comp_mul_left g hk_ne]
  simp only [mul_zero, smul_eq_mul]
  rw [intervalIntegral_periodic_nat_mul hg_per hg_int k]
  dsimp [g]
  field_simp [hk_ne]

theorem intHigherMahlerMeasure_comp_X_pow (r : ℕ) (P : ℤ[X]) {k : ℕ} (hk : 1 ≤ k) :
    intHigherMahlerMeasure r (P.comp (X ^ k)) = intHigherMahlerMeasure r P := by
  rw [intHigherMahlerMeasure, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X,
    higherMahlerMeasure_comp_X_pow r _ hk, intHigherMahlerMeasure]

/-! ## Section 2: First-nonzero-mode Newton–Girard identity and `1 / 2 ≤ m_2(P)` when `M(P) = 1` -/

/-- If `(1 - C a * X) * G` agrees with `1` in degrees `0, 1, ..., k - 1`, then `G.coeff m = a ^ m`
for all `m < k`. -/
private lemma coeff_eq_pow_of_one_sub_C_mul_X_mul {a : ℂ} {G F : ℂ[X]} {k : ℕ}
    (hmul : (1 - C a * X) * G = F) (h0 : F.coeff 0 = 1)
    (hzero : ∀ i : ℕ, 1 ≤ i → i < k → F.coeff i = 0) :
    ∀ m : ℕ, m < k → G.coeff m = a ^ m := by
  intro m
  induction m with
  | zero =>
      intro _
      have hc0 := congr_arg (fun q : ℂ[X] ↦ q.coeff 0) hmul
      rw [h0, Polynomial.mul_coeff_zero] at hc0
      have h1 : (1 - C a * X).coeff 0 = 1 := by simp
      rw [h1, one_mul] at hc0
      simp [hc0]
  | succ n ih =>
      intro hlt
      have hn_lt : n < k := Nat.lt_of_succ_lt hlt
      have hFn : F.coeff (n + 1) = 0 := hzero (n + 1) (by omega) hlt
      have hcn := congr_arg (fun q : ℂ[X] ↦ q.coeff (n + 1)) hmul
      rw [hFn, sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul] at hcn
      have hsub : G.coeff (n + 1) = a * G.coeff n := sub_eq_zero.mp hcn
      rw [hsub, ih hn_lt, pow_succ']

/-- **First-nonzero-mode Newton–Girard identity on `outerPoly`**: if `1 ≤ k` and the coefficients of
`outerPoly d lam = ∏_j (1 - lam_j X)` vanish in degrees `1, ..., k - 1`, then
`powerSum d lam k = -(k : ℂ) * (outerPoly d lam).coeff k`. -/
theorem powerSum_eq_neg_mul_coeff_of_coeff_zero_lt {d k : ℕ} (hk : 1 ≤ k) (lam : Fin d → ℂ)
    (hzero : ∀ i : ℕ, 1 ≤ i → i < k → (outerPoly d lam).coeff i = 0) :
    powerSum d lam k = -(k : ℂ) * (outerPoly d lam).coeff k := by
  set F : ℂ[X] := outerPoly d lam
  have hF0 : F.coeff 0 = 1 := outerPoly_coeff_zero d lam
  have hderiv_coeff : (derivative F).coeff (k - 1) = F.coeff k * (k : ℂ) := by
    have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have h := Polynomial.coeff_derivative F (k - 1)
    have hcast : ((k - 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by
      have hnat : ((k - 1 + 1 : ℕ) : ℂ) = (k : ℂ) := by rw [hk_eq]
      simpa using hnat
    rw [hk_eq, hcast] at h
    exact h
  have hderiv_prod : derivative F =
      ∑ j : Fin d, (-C (lam j)) * ∏ i ∈ Finset.univ.erase j, (1 - C (lam i) * X) := by
    dsimp [F, outerPoly]
    rw [Polynomial.derivative_prod_finset]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd1 : derivative (1 - C (lam j) * X) = -C (lam j) := by
      rw [derivative_sub, derivative_one, zero_sub, derivative_C_mul_X]
    rw [hd1]
    ring
  have hterm_coeff : ∀ j : Fin d,
      ((-C (lam j)) * ∏ i ∈ Finset.univ.erase j, (1 - C (lam i) * X)).coeff (k - 1) =
        -(lam j) ^ k := by
    intro j
    let G_j : ℂ[X] := ∏ i ∈ Finset.univ.erase j, (1 - C (lam i) * X)
    have hmul : (1 - C (lam j) * X) * G_j = F := by
      dsimp [G_j, F, outerPoly]
      exact Finset.mul_prod_erase Finset.univ (fun i : Fin d ↦ 1 - C (lam i) * X)
        (Finset.mem_univ j)
    have hGm : G_j.coeff (k - 1) = (lam j) ^ (k - 1) :=
      coeff_eq_pow_of_one_sub_C_mul_X_mul hmul hF0 hzero (k - 1) (by omega)
    change ((-C (lam j)) * G_j).coeff (k - 1) = -(lam j) ^ k
    rw [neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul, hGm, ← pow_succ',
      Nat.sub_add_cancel hk]
  have hsum_coeff := congr_arg (fun q : ℂ[X] ↦ q.coeff (k - 1)) hderiv_prod
  rw [hderiv_coeff, Polynomial.finsetSum_coeff] at hsum_coeff
  have hrhs : (∑ j : Fin d,
      ((-C (lam j)) * ∏ i ∈ Finset.univ.erase j, (1 - C (lam i) * X)).coeff (k - 1)) =
      -powerSum d lam k := by
    dsimp [powerSum]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hterm_coeff j
  rw [hrhs] at hsum_coeff
  linear_combination hsum_coeff

private lemma mahlerMeasure_X_pow_eq_one (r : ℕ) :
    ((X : ℂ[X]) ^ r).mahlerMeasure = 1 := by
  induction r with
  | zero =>
      simp [Polynomial.mahlerMeasure_one]
  | succ m ih =>
      rw [pow_succ, Polynomial.mahlerMeasure_mul, ih, one_mul]
      have hX : (X : ℂ[X]) = X - C 0 := by simp
      rw [hX, Polynomial.mahlerMeasure_X_sub_C]
      simp

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have ha0 : 0 ≤ f a := h0 a (Finset.mem_cons_self a t)
      have hag : f a ≤ g a := hfg a (Finset.mem_cons_self a t)
      have ht0 : 0 ≤ ∏ i ∈ t, f i :=
        Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_cons_of_mem hi)
      have htg : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
        ih (fun i hi ↦ h0 i (Finset.mem_cons_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_cons_of_mem hi))
      exact mul_le_mul hag htg ht0 (ha0.trans hag)

private lemma finset_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using finset_prod_le_prod s f (fun _ ↦ 1) h0 h1

private lemma eq_one_of_prod_eq_one_of_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) (hprod : ∏ i ∈ s, f i = 1) :
    ∀ i ∈ s, f i = 1 := by
  induction s using Finset.cons_induction with
  | empty =>
      intro i hi; simp at hi
  | cons a t _ ih =>
      have hprod_t_le1 : ∏ i ∈ t, f i ≤ 1 :=
        finset_prod_le_one t f (fun i hi ↦ h0 i (Finset.mem_cons_of_mem hi))
          (fun i hi ↦ h1 i (Finset.mem_cons_of_mem hi))
      have hprod_t_nonneg : 0 ≤ ∏ i ∈ t, f i :=
        Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_cons_of_mem hi)
      have ha0 : 0 ≤ f a := h0 a (Finset.mem_cons_self a t)
      have ha1 : f a ≤ 1 := h1 a (Finset.mem_cons_self a t)
      rw [Finset.prod_cons] at hprod
      have ha_eq : f a = 1 := by nlinarith
      have ht_eq : ∏ i ∈ t, f i = 1 := by nlinarith
      intro i hi
      rcases Finset.mem_cons.mp hi with rfl | hit
      · exact ha_eq
      · exact ih (fun j hj ↦ h0 j (Finset.mem_cons_of_mem hj))
          (fun j hj ↦ h1 j (Finset.mem_cons_of_mem hj)) ht_eq i hit

private lemma diskRoot_eq_self_of_norm_eq_one {α : ℂ} (h : ‖diskRoot α‖ = 1) :
    diskRoot α = α := by
  by_cases hle : ‖α‖ ≤ 1
  · simp [diskRoot, hle]
  · simp only [diskRoot, hle, ↓reduceIte, norm_inv, RingHomIsometric.norm_map, inv_eq_one] at h
    exact absurd h.le hle

private lemma one_le_norm_intCast {m : ℤ} (hm : m ≠ 0) : (1 : ℝ) ≤ ‖(m : ℂ)‖ := by
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hm

/-- **Universal `1 / 2` lower bound for non-monomial integer polynomials of Mahler measure `1`**:
every non-monomial `P : ℤ[X]` satisfying `(P.map (Int.castRingHom ℂ)).mahlerMeasure = 1` has
`1 / 2 ≤ intHigherMahlerMeasure 2 P` (covering all cyclotomic products without Kronecker's
theorem). -/
theorem half_le_intHigherMahlerMeasure_two_of_mahlerMeasure_eq_one {P : ℤ[X]}
    (hP : ¬ IsMonomialPoly P) (hM : (P.map (Int.castRingHom ℂ)).mahlerMeasure = 1) :
    (1 : ℝ) / 2 ≤ intHigherMahlerMeasure 2 P := by
  obtain ⟨Q, r, rfl, hdeg_Q, hlead_ne, hconst_ne⟩ := exists_factor_X_pow_of_not_isMonomialPoly hP
  rw [intHigherMahlerMeasure_mul_X_pow, intHigherMahlerMeasure]
  set q : ℂ[X] := Q.map (Int.castRingHom ℂ)
  have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  have hq_deg : 1 ≤ q.natDegree := by
    dsimp [q]; rwa [Polynomial.natDegree_map_eq_of_injective hinj]
  have hq_ne : q ≠ 0 := by
    intro h0; simp [h0] at hq_deg
  have hq_M : q.mahlerMeasure = 1 := by
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.mahlerMeasure_mul, mahlerMeasure_X_pow_eq_one, mul_one] at hM
    exact hM
  have hlead_ge1 : 1 ≤ ‖q.leadingCoeff‖ := by
    dsimp [q]; rw [Polynomial.leadingCoeff_map_of_injective hinj]
    exact one_le_norm_intCast hlead_ne
  have hconst_ge1 : 1 ≤ ‖q.coeff 0‖ := by
    dsimp [q]; rw [Polynomial.coeff_map]
    exact one_le_norm_intCast hconst_ne
  set d : ℕ := q.natDegree
  let lam : Fin d → ℂ := fun j ↦ diskRoot (polyRoots q j)
  have hlam_le1 : ∀ j : Fin d, ‖lam j‖ ≤ 1 := fun j ↦ norm_diskRoot_le_one _
  have hprod_le1 : ∏ j : Fin d, ‖lam j‖ ≤ 1 :=
    finset_prod_le_one Finset.univ (fun j ↦ ‖lam j‖)
      (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hlam_le1 j)
  have hprod_id := prod_norm_diskRoot_polyRoots_mul_mahlerMeasure_sq hq_ne
  change (∏ j : Fin d, ‖lam j‖) * q.mahlerMeasure ^ 2 = ‖q.leadingCoeff‖ * ‖q.coeff 0‖ at hprod_id
  rw [hq_M, one_pow, mul_one] at hprod_id
  have hprod_ge1 : 1 ≤ ∏ j : Fin d, ‖lam j‖ := by
    rw [hprod_id]; nlinarith
  have hprod_eq1 : ∏ j : Fin d, ‖lam j‖ = 1 := le_antisymm hprod_le1 hprod_ge1
  have hlead_eq1 : ‖q.leadingCoeff‖ = 1 := by
    have : ‖q.leadingCoeff‖ * ‖q.coeff 0‖ = 1 := hprod_id.symm.trans hprod_eq1
    nlinarith
  have hlam_norm1 : ∀ j : Fin d, ‖lam j‖ = 1 := fun j ↦
    eq_one_of_prod_eq_one_of_le_one Finset.univ (fun i ↦ ‖lam i‖)
      (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hlam_le1 i) hprod_eq1 j (Finset.mem_univ j)
  have hlam_eq : ∀ j : Fin d, lam j = polyRoots q j := fun j ↦
    diskRoot_eq_self_of_norm_eq_one (hlam_norm1 j)
  have hq_reflect : q = C q.leadingCoeff * reflect d (outerPoly d lam) := by
    rw [reflect_outerPoly_eq_reflectedRootPoly]
    conv_lhs => rw [eq_C_leadingCoeff_mul_prod_polyRoots hq_ne]
    congr 1
    dsimp [reflectedRootPoly]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [hlam_eq j]
  have hcoeff_rel : ∀ m : ℕ, m ≤ d →
      q.coeff (d - m) = q.leadingCoeff * (outerPoly d lam).coeff m := by
    intro m hmd
    have hc := congr_arg (fun p : ℂ[X] ↦ p.coeff (d - m)) hq_reflect
    rw [Polynomial.coeff_C_mul, coeff_reflect] at hc
    have hrev : revAt d (d - m) = m := by
      rw [revAt_le (Nat.sub_le d m)]
      omega
    rwa [hrev] at hc
  -- Pick the smallest `k ∈ [1, d]` with `(outerPoly d lam).coeff k ≠ 0` (exists since `k = d` works).
  let S : Finset ℕ := (Finset.Icc 1 d).filter fun m ↦ (outerPoly d lam).coeff m ≠ 0
  have hd_mem : d ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_deg, le_rfl⟩, ?_⟩
    intro h0
    have hc0 := hcoeff_rel d le_rfl
    rw [Nat.sub_self, h0, mul_zero] at hc0
    rw [hc0, norm_zero] at hconst_ge1
    linarith
  let k : ℕ := S.min' ⟨d, hd_mem⟩
  have hk_mem : k ∈ S := Finset.min'_mem S ⟨d, hd_mem⟩
  have hk_Icc : k ∈ Finset.Icc 1 d := (Finset.mem_filter.mp hk_mem).1
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_Icc).1
  have hkd : k ≤ d := (Finset.mem_Icc.mp hk_Icc).2
  have hk_ne : (outerPoly d lam).coeff k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
  have hk_min : ∀ i : ℕ, 1 ≤ i → i < k → (outerPoly d lam).coeff i = 0 := by
    intro i hi1 hik
    by_contra hne
    have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hik.le.trans hkd⟩, hne⟩
    have hle : k ≤ i := Finset.min'_le S i hi_mem
    omega
  have hcoeff_k_ge1 : 1 ≤ ‖(outerPoly d lam).coeff k‖ := by
    have hrel := hcoeff_rel k hkd
    have hqk_ne : Q.coeff (d - k) ≠ 0 := by
      intro h0
      have hmap0 : q.coeff (d - k) = 0 := by
        dsimp [q]; rw [Polynomial.coeff_map, h0, map_zero]
      rw [hmap0] at hrel
      exact hk_ne (mul_eq_zero.mp hrel.symm |>.resolve_left
        (Polynomial.leadingCoeff_ne_zero.mpr hq_ne))
    have hqk_ge1 : 1 ≤ ‖q.coeff (d - k)‖ := by
      dsimp [q]; rw [Polynomial.coeff_map]
      exact one_le_norm_intCast hqk_ne
    rw [hrel, norm_mul, hlead_eq1, one_mul] at hqk_ge1
    exact hqk_ge1
  have hps_k : powerSum d lam k = -(k : ℂ) * (outerPoly d lam).coeff k :=
    powerSum_eq_neg_mul_coeff_of_coeff_zero_lt hk1 lam hk_min
  have hterm_ge1 : 1 ≤ ‖powerSum d lam k‖ ^ 2 / (k : ℝ) ^ 2 := by
    rw [hps_k, norm_mul, norm_neg, Complex.norm_natCast, mul_pow]
    have hk_ne_r : (k : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hk_ne_r)]
    nlinarith [norm_nonneg ((outerPoly d lam).coeff k)]
  have henergy_ge1 : 1 ≤ outerPowerSumEnergy d lam := by
    have hsum := summable_outerPowerSumEnergy_term d lam hlam_le1
    have hle := hsum.le_tsum (k - 1) fun n _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hidx : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
    have hcast : ((k - 1 : ℕ) + 1 : ℝ) = (k : ℝ) := by
      have hnat : ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) := by rw [hidx]
      simpa using hnat
    rw [hidx, hcast] at hle
    exact hterm_ge1.trans hle
  have hvar := higherMahlerMeasure_two_eq_add_half_outerPowerSumEnergy hq_ne
  change higherMahlerMeasure 2 q = q.logMahlerMeasure ^ 2 + (1 / 2) * outerPowerSumEnergy d lam
    at hvar
  have hlog0 : q.logMahlerMeasure = 0 := by
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, hq_M, Real.log_one]
  rw [hvar, hlog0]
  linarith

theorem intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_mahlerMeasure_eq_one {P : ℤ[X]}
    (hP : ¬ IsMonomialPoly P) (hM : (P.map (Int.castRingHom ℂ)).mahlerMeasure = 1) :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) < intHigherMahlerMeasure 2 P :=
  intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_rational.trans
    ((by norm_num : (309 : ℝ) / 1000 < 1 / 2).trans_le
      (half_le_intHigherMahlerMeasure_two_of_mahlerMeasure_eq_one hP hM))

/-! ## Section 3: The golden equality family and complete integer quadratic classification -/

/-- Exact evaluation on the four quadratic golden polynomials `± (X^2 ± X - 1)`. -/
theorem intHigherMahlerMeasure_two_X_sq_add_X_sub_one :
    intHigherMahlerMeasure 2 (X ^ 2 + X - 1 : ℤ[X]) =
      intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) := by
  have hcomp : ((X ^ 2 - X - 1 : ℤ[X]).comp (-X)) = X ^ 2 + X - 1 := by
    simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp]
    ring
  rw [← hcomp, intHigherMahlerMeasure_comp_neg_X]

/-- Every member `C ε₁ * (X ^ (2 * k) + C ε₂ * X ^ k - 1) * X ^ m` (`|ε₁| = |ε₂| = 1`, `1 ≤ k`) of
the infinite golden family attains `m_2(X^2 - X - 1) = (log φ)^2 + (1 / 2) * Li_2(φ⁻⁴)`. -/
theorem intHigherMahlerMeasure_two_golden_family {m k : ℕ} (hk : 1 ≤ k) {ε₁ ε₂ : ℤ}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) :
    intHigherMahlerMeasure 2 (C ε₁ * (X ^ (2 * k) + C ε₂ * X ^ k - 1) * X ^ m : ℤ[X]) =
      intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) := by
  rw [intHigherMahlerMeasure_mul_X_pow]
  have hsign1 : intHigherMahlerMeasure 2 (C ε₁ * (X ^ (2 * k) + C ε₂ * X ^ k - 1) : ℤ[X]) =
      intHigherMahlerMeasure 2 (X ^ (2 * k) + C ε₂ * X ^ k - 1 : ℤ[X]) := by
    rcases hε₁ with rfl | rfl
    · simp
    · rw [map_neg, map_one, neg_one_mul, intHigherMahlerMeasure_neg]
  rw [hsign1]
  have hcomp : (X ^ (2 * k) + C ε₂ * X ^ k - 1 : ℤ[X]) =
      (X ^ 2 + C ε₂ * X - 1 : ℤ[X]).comp (X ^ k) := by
    simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp]
    rw [← pow_mul, mul_comm k 2]
  rw [hcomp, intHigherMahlerMeasure_comp_X_pow 2 _ hk]
  rcases hε₂ with rfl | rfl
  · simpa using intHigherMahlerMeasure_two_X_sq_add_X_sub_one
  · have : (X ^ 2 + C (-1 : ℤ) * X - 1 : ℤ[X]) = X ^ 2 - X - 1 := by
      simp [sub_eq_add_neg]
    rw [this]

/-- If `p : ℂ[X]` is nonzero and `2 ≤ p.mahlerMeasure`, then `m_2(X^2 - X - 1) < m_2(p)`. -/
theorem intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_two_le_mahlerMeasure {p : ℂ[X]}
    (hp : p ≠ 0) (hM : 2 ≤ p.mahlerMeasure) :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) < higherMahlerMeasure 2 p := by
  have hexp_lt2 : Real.exp ((3 : ℝ) / 5) < 2 := by
    have h1 : (4 : ℝ) / 5 ≤ Real.exp (-(1 : ℝ) / 5) := by
      have := Real.add_one_le_exp (-(1 : ℝ) / 5)
      linarith
    have hcube : ((4 : ℝ) / 5) ^ 3 ≤ (Real.exp (-(1 : ℝ) / 5)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) h1 3
    rw [← Real.exp_nat_mul] at hcube
    have hneg : (3 : ℕ) * (-(1 : ℝ) / 5) = -((3 : ℝ) / 5) := by norm_num
    rw [hneg, Real.exp_neg] at hcube
    have hhalf : (1 : ℝ) / 2 < (Real.exp ((3 : ℝ) / 5))⁻¹ := by
      norm_num at hcube; linarith
    have hexp_pos : 0 < Real.exp ((3 : ℝ) / 5) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_right hhalf hexp_pos
    rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul
    linarith
  have hlog_gt : (3 : ℝ) / 5 < p.logMahlerMeasure := by
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
    exact (Real.lt_log_iff_exp_lt (by linarith : 0 < p.mahlerMeasure)).mpr
      (hexp_lt2.trans_le hM)
  have hsq_gt : ((3 : ℝ) / 5) ^ 2 < p.logMahlerMeasure ^ 2 :=
    pow_lt_pow_left₀ hlog_gt (by norm_num) (by omega)
  have hvar := higherMahlerMeasure_two_eq_add_half_outerPowerSumEnergy hp
  have henergy_nonneg :
      0 ≤ outerPowerSumEnergy p.natDegree (fun j ↦ diskRoot (polyRoots p j)) :=
    tsum_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  have h36 : (309 : ℝ) / 1000 < higherMahlerMeasure 2 p := by
    rw [hvar]
    norm_num at hsq_gt
    linarith
  exact intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_rational.trans h36

private lemma norm_leadingCoeff_le_mahlerMeasure (p : ℂ[X]) :
    ‖p.leadingCoeff‖ ≤ p.mahlerMeasure := by
  by_cases hp : p = 0
  · subst hp; simp
  rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  have hprod_ge1 : (1 : ℝ) ≤ (p.roots.map fun a ↦ max (1 : ℝ) ‖a‖).prod := by
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons]
        have ha : (1 : ℝ) ≤ max 1 ‖a‖ := le_max_left 1 ‖a‖
        nlinarith
  nlinarith [norm_nonneg p.leadingCoeff]

private lemma norm_coeff_zero_le_mahlerMeasure (p : ℂ[X]) :
    ‖p.coeff 0‖ ≤ p.mahlerMeasure := by
  by_cases hp : p = 0
  · subst hp; simp
  have h0 : ‖p.coeff 0‖ = ‖p.leadingCoeff‖ * ∏ j : Fin p.natDegree, ‖polyRoots p j‖ := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    conv_lhs => rw [eq_C_leadingCoeff_mul_prod_polyRoots hp]
    simp only [eval_mul, eval_C, Polynomial.eval_prod, eval_sub, eval_X, zero_sub,
      norm_mul, norm_prod, norm_neg]
  have hM : p.mahlerMeasure =
      ‖p.leadingCoeff‖ * ∏ j : Fin p.natDegree, max (1 : ℝ) ‖polyRoots p j‖ := by
    have hlen : p.roots.toList.length = p.natDegree := by
      rw [Multiset.length_toList]
      exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits p)
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
    congr 1
    rw [← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe]
    conv_lhs => rw [← List.ofFn_get p.roots.toList]
    rw [List.map_ofFn, Fin.prod_ofFn]
    exact (Finset.prod_congr rfl fun _ _ ↦ rfl).trans
      (Fin.prod_congr' (M := ℝ) (fun j : Fin p.natDegree ↦ max (1 : ℝ) ‖polyRoots p j‖) hlen)
  rw [h0, hM]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact finset_prod_le_prod Finset.univ (fun j ↦ ‖polyRoots p j‖)
    (fun j ↦ max (1 : ℝ) ‖polyRoots p j‖) (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ le_max_right 1 _

private lemma quadratic_decomposition {Q : ℤ[X]} (hdeg : Q.natDegree = 2) :
    Q = C (Q.coeff 2) * X ^ 2 + C (Q.coeff 1) * X + C (Q.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  · have hlt : Q.natDegree < n + 3 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    have h1 : n + 3 ≠ 2 := by omega
    simp [h1]

private lemma not_isMonomialPoly_of_natDegree_two_coeff_zero {Q : ℤ[X]}
    (hdeg : Q.natDegree = 2) (hc0 : Q.coeff 0 ≠ 0) : ¬ IsMonomialPoly Q := by
  rintro ⟨c, r, h⟩
  have h0 := congr_arg (fun q : ℤ[X] ↦ q.coeff 0) h
  have h2 := congr_arg (fun q : ℤ[X] ↦ q.coeff 2) h
  rw [Polynomial.coeff_C_mul_X_pow] at h0 h2
  have hc2 : Q.coeff 2 ≠ 0 := by
    rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0' ↦ by simp [h0'] at hdeg)
  by_cases hr0 : r = 0
  · subst hr0; simp at h2; exact hc2 h2
  · have hne : (0 : ℕ) ≠ r := Ne.symm hr0
    simp [hne] at h0; exact hc0 h0

private lemma monic_quadratic_gt_golden {b c₀ : ℤ} (hb : 1 ≤ b) (hc₀ : c₀ = 1 ∨ c₀ = -1)
    (hne : ¬ (b = 1 ∧ c₀ = -1)) :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) <
      intHigherMahlerMeasure 2 (X ^ 2 + C b * X + C c₀ : ℤ[X]) := by
  set Q : ℤ[X] := X ^ 2 + C b * X + C c₀
  have hQ0 : Q.coeff 0 = c₀ := by
    dsimp [Q]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hQ2 : Q.coeff 2 = 1 := by
    dsimp [Q]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hQ_deg : Q.natDegree = 2 := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hQ2]; norm_num))
    dsimp [Q]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le 2) ?_)
    exact ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans (by omega)
  have hnot_mono : ¬ IsMonomialPoly Q :=
    not_isMonomialPoly_of_natDegree_two_coeff_zero hQ_deg
      (by rw [hQ0]; rcases hc₀ with rfl | rfl <;> norm_num)
  set q : ℂ[X] := Q.map (Int.castRingHom ℂ)
  have hq_ne : q ≠ 0 := by
    intro h0
    have := congr_arg (fun p : ℂ[X] ↦ p.coeff 2) h0
    dsimp [q] at this; rw [Polynomial.coeff_map, hQ2] at this; norm_num at this
  rcases hc₀ with rfl | rfl
  · -- Case `c₀ = 1`: `b = 1` (`X^2 + X + 1`, `M = 1`), `b = 2` (`(X + 1)^2`, `M = 1`), or `b ≥ 3` (`M ≥ 2`).
    by_cases hb1 : b = 1
    · subst hb1
      refine intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_mahlerMeasure_eq_one hnot_mono ?_
      let ω₁ : ℂ := ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
      let ω₂ : ℂ := ((-1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
      have hfac : q = (X - C ω₁) * (X - C ω₂) := by
        dsimp [q, Q, ω₁, ω₂]
        simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
          Polynomial.map_one, map_one]
        have hmul : (((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) *
            (((-1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
          calc
            (((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) *
                (((-1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)
              = ((-1 / 2 : ℝ) : ℂ) ^ 2 -
                  ((Real.sqrt 3 / 2 : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 := by ring
            _ = ((((-1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2) : ℝ) : ℂ) := by
                  rw [Complex.I_sq]; push_cast; ring
            _ = 1 := by
                  have hreal : (-1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
                    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
                    norm_num
                  rw [hreal, Complex.ofReal_one]
        calc
          (X ^ 2 + 1 * X + 1 : ℂ[X])
            = X ^ 2 - C (ω₁ + ω₂) * X + C (ω₁ * ω₂) := by
                have hadd : ω₁ + ω₂ = -1 := by dsimp [ω₁, ω₂]; push_cast; ring
                rw [hadd, hmul, map_neg, map_one]; ring
          _ = (X - C ω₁) * (X - C ω₂) := by simp only [map_add, map_mul]; ring
      have hnorm1 : ‖ω₁‖ = 1 := by
        have hsq1 : ‖ω₁‖ ^ 2 = 1 := by
          rw [← Complex.normSq_eq_norm_sq]
          dsimp [ω₁]
          have hre :
              (((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I).re = -1 / 2 := by
            simp
          have him : (((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I).im =
              Real.sqrt 3 / 2 := by simp
          rw [Complex.normSq_apply, hre, him]
          have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
          nlinarith
        nlinarith [norm_nonneg ω₁]
      have hnorm2 : ‖ω₂‖ = 1 := by
        have hconj : starRingEnd ℂ ω₁ = ω₂ := by
          dsimp [ω₁, ω₂]; simp [map_ofNat]; ring
        rw [← hconj, RingHomIsometric.norm_map, hnorm1]
      change q.mahlerMeasure = 1
      rw [hfac, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C,
        Polynomial.mahlerMeasure_X_sub_C, hnorm1, hnorm2]
      norm_num
    · by_cases hb2 : b = 2
      · subst hb2
        refine intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_mahlerMeasure_eq_one hnot_mono ?_
        have hfac : q = (X - C (-1 : ℂ)) * (X - C (-1 : ℂ)) := by
          dsimp [q, Q]
          simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
            Polynomial.map_one, Polynomial.map_ofNat, map_one, map_ofNat, map_neg]
          ring
        change q.mahlerMeasure = 1
        rw [hfac, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C]
        norm_num
      · -- `b ≥ 3`: real roots `(-b ± √(b^2 - 4)) / 2` give `M(q) ≥ 2`.
        have hb3 : (3 : ℝ) ≤ (b : ℝ) := by
          have : 3 ≤ b := by omega
          exact_mod_cast this
        set Δ : ℝ := (b : ℝ) ^ 2 - 4
        have hΔ_ge1 : 1 ≤ Δ := by dsimp [Δ]; nlinarith
        have hsqrt_ge1 : 1 ≤ Real.sqrt Δ := by
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt Δ := Real.sqrt_le_sqrt hΔ_ge1
        let r₁ : ℝ := (-(b : ℝ) - Real.sqrt Δ) / 2
        let r₂ : ℝ := (-(b : ℝ) + Real.sqrt Δ) / 2
        have hfac : q = (X - C (r₁ : ℂ)) * (X - C (r₂ : ℂ)) := by
          dsimp [q, Q]
          simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
            Polynomial.map_C, Polynomial.map_one, map_one, Int.coe_castRingHom]
          have hadd : (r₁ : ℂ) + (r₂ : ℂ) = -(b : ℂ) := by
            rw [← Complex.ofReal_add]; dsimp [r₁, r₂]; push_cast; ring
          have hmul : (r₁ : ℂ) * (r₂ : ℂ) = 1 := by
            rw [← Complex.ofReal_mul]
            have hreal : r₁ * r₂ = 1 := by
              dsimp [r₁, r₂]
              have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt (by linarith)
              calc (-(b : ℝ) - Real.sqrt Δ) / 2 * ((-(b : ℝ) + Real.sqrt Δ) / 2)
                  = ((b : ℝ) ^ 2 - Real.sqrt Δ ^ 2) / 4 := by ring
                _ = 1 := by rw [hsq]; dsimp [Δ]; ring
            rw [hreal, Complex.ofReal_one]
          calc
            (X ^ 2 + C (b : ℂ) * X + 1 : ℂ[X])
              = X ^ 2 - C ((r₁ : ℂ) + (r₂ : ℂ)) * X + C ((r₁ : ℂ) * (r₂ : ℂ)) := by
                  rw [hadd, hmul, map_neg, map_one]; ring
            _ = (X - C (r₁ : ℂ)) * (X - C (r₂ : ℂ)) := by simp only [map_add, map_mul]; ring
        have hM2 : 2 ≤ q.mahlerMeasure := by
          rw [hfac, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C,
            Polynomial.mahlerMeasure_X_sub_C]
          have hr1 : 2 ≤ ‖(r₁ : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            have hneg : r₁ < 0 := by dsimp [r₁]; linarith
            rw [abs_of_neg hneg]; dsimp [r₁]; linarith
          have hm1 : 2 ≤ max (1 : ℝ) ‖(r₁ : ℂ)‖ := hr1.trans (le_max_right 1 _)
          have hm2 : 1 ≤ max (1 : ℝ) ‖(r₂ : ℂ)‖ := le_max_left 1 _
          nlinarith
        exact intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_two_le_mahlerMeasure hq_ne hM2
  · -- Case `c₀ = -1`: since `¬ (b = 1 ∧ -1 = -1)`, `b ≥ 2`, so real root gives `M(q) ≥ 2`.
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by
      have : 2 ≤ b := by omega
      exact_mod_cast this
    set Δ : ℝ := (b : ℝ) ^ 2 + 4
    have hΔ_ge4 : 4 ≤ Δ := by dsimp [Δ]; nlinarith
    have hsqrt_ge2 : 2 ≤ Real.sqrt Δ := by
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc (2 : ℝ) = Real.sqrt 4 := h4.symm
        _ ≤ Real.sqrt Δ := Real.sqrt_le_sqrt hΔ_ge4
    let r₁ : ℝ := (-(b : ℝ) - Real.sqrt Δ) / 2
    let r₂ : ℝ := (-(b : ℝ) + Real.sqrt Δ) / 2
    have hfac : q = (X - C (r₁ : ℂ)) * (X - C (r₂ : ℂ)) := by
      dsimp [q, Q]
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_neg, Polynomial.map_one, map_neg, map_one,
        Int.coe_castRingHom]
      have hadd : (r₁ : ℂ) + (r₂ : ℂ) = -(b : ℂ) := by
        rw [← Complex.ofReal_add]; dsimp [r₁, r₂]; push_cast; ring
      have hmul : (r₁ : ℂ) * (r₂ : ℂ) = -1 := by
        rw [← Complex.ofReal_mul]
        have hreal : r₁ * r₂ = -1 := by
          dsimp [r₁, r₂]
          have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt (by linarith)
          calc (-(b : ℝ) - Real.sqrt Δ) / 2 * ((-(b : ℝ) + Real.sqrt Δ) / 2)
              = ((b : ℝ) ^ 2 - Real.sqrt Δ ^ 2) / 4 := by ring
            _ = -1 := by rw [hsq]; dsimp [Δ]; ring
        rw [hreal, Complex.ofReal_neg, Complex.ofReal_one]
      calc
        (X ^ 2 + C (b : ℂ) * X + -1 : ℂ[X])
          = X ^ 2 - C ((r₁ : ℂ) + (r₂ : ℂ)) * X + C ((r₁ : ℂ) * (r₂ : ℂ)) := by
              simp only [hadd, hmul, map_neg, map_one]; ring
        _ = (X - C (r₁ : ℂ)) * (X - C (r₂ : ℂ)) := by simp only [map_add, map_mul]; ring
    have hM2 : 2 ≤ q.mahlerMeasure := by
      rw [hfac, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C,
        Polynomial.mahlerMeasure_X_sub_C]
      have hr1 : 2 ≤ ‖(r₁ : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have hneg : r₁ < 0 := by dsimp [r₁]; linarith
        rw [abs_of_neg hneg]; dsimp [r₁]; linarith
      have hm1 : 2 ≤ max (1 : ℝ) ‖(r₁ : ℂ)‖ := hr1.trans (le_max_right 1 _)
      have hm2 : 1 ≤ max (1 : ℝ) ‖(r₂ : ℂ)‖ := le_max_left 1 _
      nlinarith
    exact intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_two_le_mahlerMeasure hq_ne hM2

private lemma eq_one_or_neg_one_of_ne_zero_of_not_two_le_abs {m : ℤ}
    (hm : m ≠ 0) (h2 : ¬ 2 ≤ |m|) : m = 1 ∨ m = -1 := by
  cases le_or_gt 0 m with
  | inl h =>
      rw [abs_of_nonneg h] at h2
      omega
  | inr h =>
      rw [abs_of_neg h] at h2
      omega

/-- **Complete strict classification of integer quadratics**: for every `Q : ℤ[X]` with
`Q.natDegree = 2` and `Q.coeff 0 ≠ 0` outside the four golden quadratics
`± (X^2 ± X - 1)`, `m_2(X^2 - X - 1) < m_2(Q)`. -/
theorem intHigherMahlerMeasure_two_quadratic_gt_of_ne_golden {Q : ℤ[X]}
    (hdeg : Q.natDegree = 2) (hc0 : Q.coeff 0 ≠ 0)
    (hne : Q ≠ X ^ 2 - X - 1 ∧ Q ≠ X ^ 2 + X - 1 ∧
      Q ≠ -(X ^ 2 - X - 1) ∧ Q ≠ -(X ^ 2 + X - 1)) :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) < intHigherMahlerMeasure 2 Q := by
  have hQ_decomp := quadratic_decomposition hdeg
  have hc2_ne : Q.coeff 2 ≠ 0 := by
    rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hdeg)
  set q : ℂ[X] := Q.map (Int.castRingHom ℂ)
  have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  have hq_ne : q ≠ 0 := fun h0 ↦ hc0 (by
    have := congr_arg (fun p : ℂ[X] ↦ p.coeff 0) h0
    dsimp [q] at this; rw [Polynomial.coeff_map] at this
    exact hinj (this.trans (map_zero _).symm))
  have hnorm_int : ∀ m : ℤ, ‖Int.castRingHom ℂ m‖ = ((|m| : ℤ) : ℝ) := fun m ↦ by
    change ‖(m : ℂ)‖ = ((|m| : ℤ) : ℝ)
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, Int.cast_abs]
  by_cases hlead2 : 2 ≤ |Q.coeff 2|
  · refine intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_two_le_mahlerMeasure hq_ne ?_
    refine le_trans ?_ (norm_leadingCoeff_le_mahlerMeasure q)
    dsimp [q]
    rw [Polynomial.leadingCoeff_map_of_injective hinj, Polynomial.leadingCoeff, hdeg, hnorm_int]
    exact_mod_cast hlead2
  by_cases hconst2 : 2 ≤ |Q.coeff 0|
  · refine intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_two_le_mahlerMeasure hq_ne ?_
    refine le_trans ?_ (norm_coeff_zero_le_mahlerMeasure q)
    dsimp [q]
    rw [Polynomial.coeff_map, hnorm_int]
    exact_mod_cast hconst2
  -- Now `|Q.coeff 2| = 1` and `|Q.coeff 0| = 1`.
  have hc2_unit : Q.coeff 2 = 1 ∨ Q.coeff 2 = -1 :=
    eq_one_or_neg_one_of_ne_zero_of_not_two_le_abs hc2_ne hlead2
  have hc0_unit : Q.coeff 0 = 1 ∨ Q.coeff 0 = -1 :=
    eq_one_or_neg_one_of_ne_zero_of_not_two_le_abs hc0 hconst2
  -- Normalize `leadingCoeff = 1` via `Q₁ = C (Q.coeff 2) * Q`.
  let s : ℤ := Q.coeff 2
  have hs_sq : s * s = 1 := by rcases hc2_unit with h | h <;> dsimp [s] <;> rw [h] <;> norm_num
  let b₁ : ℤ := s * Q.coeff 1
  let c₀ : ℤ := s * Q.coeff 0
  have hc₀_unit : c₀ = 1 ∨ c₀ = -1 := by
    dsimp [c₀]; rcases hc2_unit with h2 | h2 <;> rcases hc0_unit with h0 | h0 <;>
      dsimp [s] <;> rw [h2, h0] <;> decide
  have hQ₁_eq : C s * Q = X ^ 2 + C b₁ * X + C c₀ := by
    conv_lhs => rw [hQ_decomp]
    dsimp [b₁, c₀]
    simp only [mul_add, ← mul_assoc, ← C_mul]
    change C (s * s) * X ^ 2 + C (s * Q.coeff 1) * X + C (s * Q.coeff 0) = _
    rw [hs_sq, map_one, one_mul]
  have hm2_Q₁ : intHigherMahlerMeasure 2 Q =
      intHigherMahlerMeasure 2 (X ^ 2 + C b₁ * X + C c₀ : ℤ[X]) := by
    rw [← hQ₁_eq]
    rcases hc2_unit with h2 | h2
    · dsimp [s]; rw [h2, map_one, one_mul]
    · dsimp [s]; rw [h2, map_neg, map_one, neg_one_mul, intHigherMahlerMeasure_neg]
  by_cases hb0 : b₁ = 0
  · -- `X^2 ± 1` has Mahler measure `1`.
    rw [hm2_Q₁, hb0, map_zero, zero_mul, add_zero]
    have hnot_m1 : ¬ IsMonomialPoly (X ^ 2 + C c₀ : ℤ[X]) := by
      refine not_isMonomialPoly_of_natDegree_two_coeff_zero ?_ ?_
      · refine le_antisymm ((Polynomial.natDegree_add_le _ _).trans
            (max_le (Polynomial.natDegree_X_pow_le 2) (by simp)))
          (Polynomial.le_natDegree_of_ne_zero ?_)
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        norm_num
      · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        rcases hc₀_unit with hc0_eq | hc0_eq <;> rw [hc0_eq] <;> norm_num
    refine intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_mahlerMeasure_eq_one hnot_m1 ?_
    rcases hc₀_unit with hc0_eq | hc0_eq
    · rw [hc0_eq]
      have hfac : ((X ^ 2 + C (1 : ℤ) : ℤ[X]).map (Int.castRingHom ℂ)) =
          (X - C Complex.I) * (X - C (-Complex.I)) := by
        simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_one, map_one]
        calc
          (X ^ 2 + 1 : ℂ[X]) = X ^ 2 - C (Complex.I ^ 2) := by
            rw [Complex.I_sq, map_neg, map_one]; ring
          _ = (X - C Complex.I) * (X - C (-Complex.I)) := by simp only [map_neg, map_pow]; ring
      rw [hfac, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C,
        Polynomial.mahlerMeasure_X_sub_C]
      simp
    · rw [hc0_eq]
      have hfac : ((X ^ 2 + C (-1 : ℤ) : ℤ[X]).map (Int.castRingHom ℂ)) =
          (X - C (1 : ℂ)) * (X - C (-1 : ℂ)) := by
        simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_neg, Polynomial.map_one, map_neg, map_one]
        ring
      rw [hfac, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C,
        Polynomial.mahlerMeasure_X_sub_C]
      norm_num
  -- Now `b₁ ≠ 0`; replace `b₁` by `|b₁| ≥ 1` via `X ↦ -X` when `b₁ < 0`.
  rcases lt_or_gt_of_ne hb0 with hb_neg | hb_pos
  · have habs_pos : 1 ≤ -b₁ := by omega
    have hcomp_neg : ((X ^ 2 + C (-b₁) * X + C c₀ : ℤ[X]).comp (-X)) =
        X ^ 2 + C b₁ * X + C c₀ := by
      simp only [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.mul_comp,
        Polynomial.neg_comp, Polynomial.X_comp, Polynomial.C_comp, map_neg]
      ring
    rw [hm2_Q₁, ← hcomp_neg, intHigherMahlerMeasure_comp_neg_X]
    refine monic_quadratic_gt_golden habs_pos hc₀_unit ?_
    rintro ⟨hb_eq, hc_eq⟩
    have hb1_val : b₁ = -1 := by omega
    have hQ_from_Q₁ : Q = C s * (X ^ 2 - X - 1) := by
      calc
        Q = C (s * s) * Q := by rw [hs_sq, map_one, one_mul]
        _ = C s * (C s * Q) := by rw [C_mul, mul_assoc]
        _ = C s * (X ^ 2 + C (-1 : ℤ) * X + C (-1 : ℤ)) := by rw [hQ₁_eq, hb1_val, hc_eq]
        _ = C s * (X ^ 2 - X - 1) := by simp [sub_eq_add_neg]
    rcases hc2_unit with h2 | h2
    · dsimp [s] at hQ_from_Q₁; rw [h2, map_one, one_mul] at hQ_from_Q₁
      exact hne.1 hQ_from_Q₁
    · dsimp [s] at hQ_from_Q₁; rw [h2, map_neg, map_one, neg_one_mul] at hQ_from_Q₁
      exact hne.2.2.1 hQ_from_Q₁
  · have habs_pos : 1 ≤ b₁ := by omega
    rw [hm2_Q₁]
    refine monic_quadratic_gt_golden habs_pos hc₀_unit ?_
    rintro ⟨hb_eq, hc_eq⟩
    have hQ_from_Q₁ : Q = C s * (X ^ 2 + X - 1) := by
      calc
        Q = C (s * s) * Q := by rw [hs_sq, map_one, one_mul]
        _ = C s * (C s * Q) := by rw [C_mul, mul_assoc]
        _ = C s * (X ^ 2 + C (1 : ℤ) * X + C (-1 : ℤ)) := by rw [hQ₁_eq, hb_eq, hc_eq]
        _ = C s * (X ^ 2 + X - 1) := by simp [sub_eq_add_neg]
    rcases hc2_unit with h2 | h2
    · dsimp [s] at hQ_from_Q₁; rw [h2, map_one, one_mul] at hQ_from_Q₁
      exact hne.2.1 hQ_from_Q₁
    · dsimp [s] at hQ_from_Q₁; rw [h2, map_neg, map_one, neg_one_mul] at hQ_from_Q₁
      exact hne.2.2.2 hQ_from_Q₁

/-- **Sharp lower bound over all integer quadratics with nonzero constant term**: every `Q : ℤ[X]`
with `Q.natDegree = 2` and `Q.coeff 0 ≠ 0` satisfies `m_2(X^2 - X - 1) ≤ m_2(Q)`. -/
theorem intHigherMahlerMeasure_two_quadratic_ge {Q : ℤ[X]}
    (hdeg : Q.natDegree = 2) (hc0 : Q.coeff 0 ≠ 0) :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) ≤ intHigherMahlerMeasure 2 Q := by
  by_cases h1 : Q = X ^ 2 - X - 1
  · subst h1; exact le_rfl
  by_cases h2 : Q = X ^ 2 + X - 1
  · subst h2; exact intHigherMahlerMeasure_two_X_sq_add_X_sub_one.symm.le
  by_cases h3 : Q = -(X ^ 2 - X - 1)
  · subst h3; rw [intHigherMahlerMeasure_neg]
  by_cases h4 : Q = -(X ^ 2 + X - 1)
  · subst h4; rw [intHigherMahlerMeasure_neg, intHigherMahlerMeasure_two_X_sq_add_X_sub_one]
  exact (intHigherMahlerMeasure_two_quadratic_gt_of_ne_golden hdeg hc0 ⟨h1, h2, h3, h4⟩).le

/-- **Equality characterization for integer quadratics**: for `Q : ℤ[X]` with `Q.natDegree = 2`
and `Q.coeff 0 ≠ 0`, `m_2(Q) = m_2(X^2 - X - 1)` holds if and only if
`Q ∈ {X^2 - X - 1, X^2 + X - 1, -(X^2 - X - 1), -(X^2 + X - 1)}`. -/
theorem intHigherMahlerMeasure_two_quadratic_eq_iff {Q : ℤ[X]}
    (hdeg : Q.natDegree = 2) (hc0 : Q.coeff 0 ≠ 0) :
    intHigherMahlerMeasure 2 Q = intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) ↔
      (Q = X ^ 2 - X - 1 ∨ Q = X ^ 2 + X - 1 ∨
        Q = -(X ^ 2 - X - 1) ∨ Q = -(X ^ 2 + X - 1)) := by
  constructor
  · intro heq
    by_contra hnot
    simp only [not_or] at hnot
    exact (ne_of_gt (intHigherMahlerMeasure_two_quadratic_gt_of_ne_golden hdeg hc0 hnot)) heq
  · rintro (rfl | rfl | rfl | rfl)
    · rfl
    · exact intHigherMahlerMeasure_two_X_sq_add_X_sub_one
    · exact intHigherMahlerMeasure_neg 2 _
    · rw [intHigherMahlerMeasure_neg, intHigherMahlerMeasure_two_X_sq_add_X_sub_one]

end TruthMines.HigherMahlerMeasure
