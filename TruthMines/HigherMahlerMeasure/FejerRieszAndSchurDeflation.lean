import TruthMines.HigherMahlerMeasure.EdgeGapSchwarzPick

/-!
# Fejér–Riesz Polynomial Autocorrelation, `M ≥ φ` Unbalanced Exclusion, and Schur–Geronimus Deflation

This module establishes three further components toward Remark 17 and sharp Theorem 4 of
M. N. Lalín and K. Sinha (*Ramanujan J.* **26** (2011), 257–294, DOI `10.1007/s11139-010-9278-6`):

1. **Exact Fejér–Riesz polynomial autocorrelation factorization
   (`mul_conjReflect_eq_mahlerMeasure_sq_mul_conjOuterPoly`)**: for every nonzero complex
   polynomial `p : ℂ[X]` with `‖p.leadingCoeff‖ = 1` and `d = p.natDegree`, setting
   `G = conjOuterPoly d (diskRoot ∘ polyRoots p)`, equality of moduli `‖p(z)‖ = M ‖G(z)‖` on the
   unit circle lifts to the exact polynomial identity
   `p * conjReflect d p = C (M^2) * (G * conjReflect d G)` in `ℂ[X]`.
2. **Edge-gap autocorrelation congruence and universal `M(P₀) ≥ φ` unbalanced exclusion
   (`conjOuterPoly_mul_conjReflect_coeff_edgeGap`,
   `intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_goldenRatio_le_mahlerMeasure`)**: for any
   integer polynomial `P₀ : ℤ[X]` with `|P₀.coeff 0| = |P₀.leadingCoeff| = 1`, unbalanced two-sided
   edge gap `1 ≤ k` (`2 * k < d`), and nonzero edge-sum `N_k = c_0 c_k + c_d c_{d-k} ≠ 0`,
   `(G * conjReflect d G).coeff m = 0` for `1 ≤ m < k` and
   `(G * conjReflect d G).coeff k = conj (G.coeff d) * N_k ≠ 0`, ruling out binomial collapse at
   `M = φ` and proving `m_2(X^2 - X - 1) < m_2(P₀)` whenever `φ ≤ M(P₀)`.
3. **Schur–Geronimus degree deflation (`schurDeflate`) and sharp even-moment transfer
   (`intHigherMahlerMeasure_even_ge_pow_of_two_ge`)**: algebraic reconstruction
   `G = Q₀ + C (G.coeff d) * X * conjReflect (d - 1) Q₀`, strict unit-circle zero-freeness of `Q₀`,
   exact `k = 1` edge-mode formulas for `Q₀`, and transfer of `m_2(X^2 - X - 1) ≤ m_2(P)` to all
   even moments `m_{2h}(P) ≥ m_2(X^2 - X - 1)^h` (`1 ≤ h`).
-/

set_option autoImplicit false

namespace TruthMines.HigherMahlerMeasure

open Polynomial Real Finset MeasureTheory

/-! ## Section 1: Unit-circle identity theorem and Fejér–Riesz autocorrelation factorization -/

lemma natDegree_conjReflect_le {d : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ d) :
    (conjReflect d q).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
  dsimp [conjReflect]
  rw [coeff_reflect]
  have hrev : revAt d N = N := revAt_eq_self_of_lt hN
  rw [hrev, Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt hN),
    map_zero]

lemma conjReflect_conjReflect {d : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ d) :
    conjReflect d (conjReflect d q) = q := by
  have hcr : (conjReflect d q).natDegree ≤ d := natDegree_conjReflect_le hq
  have hcc : (conjReflect d (conjReflect d q)).natDegree ≤ d := natDegree_conjReflect_le hcr
  ext m
  by_cases hm : m ≤ d
  · rw [conjReflect_coeff _ hm, conjReflect_coeff _ (Nat.sub_le d m),
      show d - (d - m) = m by omega, RingHomCompTriple.comp_apply, RingHom.id_apply]
  · have hgt : d < m := Nat.lt_of_not_ge hm
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hcc.trans_lt hgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt hgt)]

/-- A complex polynomial vanishing identically on the unit circle `‖z‖ = 1` is the zero polynomial. -/
lemma eq_zero_of_eval_eq_zero_on_unitCircle {P : ℂ[X]}
    (h : ∀ z : ℂ, ‖z‖ = 1 → P.eval z = 0) : P = 0 := by
  have havg : circleAverage (fun z ↦ ‖P.eval z‖ ^ 2) 0 1 = 0 := by
    rw [Real.circleAverage_def]
    have hfun : (fun θ : ℝ ↦ ‖P.eval (circleMap 0 1 θ)‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
      ext θ
      have hz1 : ‖circleMap 0 1 θ‖ = 1 := by simp [circleMap]
      simp [h _ hz1]
    simp [hfun]
  rw [circleAverage_norm_eval_sq_eq_sum_norm_coeff_sq (le_refl P.natDegree)] at havg
  have hall : ∀ j ∈ Finset.range (P.natDegree + 1), ‖P.coeff j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp havg
  ext j
  rw [Polynomial.coeff_zero]
  by_cases hj : j ≤ P.natDegree
  · have hsq0 := hall j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hj)

lemma eq_of_eval_eq_on_unitCircle {P Q : ℂ[X]}
    (h : ∀ z : ℂ, ‖z‖ = 1 → P.eval z = Q.eval z) : P = Q := by
  refine sub_eq_zero.mp (eq_zero_of_eval_eq_zero_on_unitCircle fun z hz ↦ ?_)
  rw [eval_sub, h z hz, sub_self]

lemma eval_conjReflect_on_unitCircle {d : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ d)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (conjReflect d q).eval z = z ^ d * starRingEnd ℂ (q.eval z) := by
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hz_conj : starRingEnd ℂ z = z⁻¹ := by
    have hmul : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
    exact eq_inv_of_mul_eq_one_right hmul
  have hcr_deg : (conjReflect d q).natDegree < d + 1 :=
    Nat.lt_succ_of_le (natDegree_conjReflect_le hq)
  have hq_deg : q.natDegree < d + 1 := Nat.lt_succ_of_le hq
  rw [Polynomial.eval_eq_sum_range' hcr_deg, Polynomial.eval_eq_sum_range' hq_deg]
  rw [← Finset.sum_range_reflect (fun m ↦ (conjReflect d q).coeff m * z ^ m) (d + 1)]
  simp only [Nat.add_sub_cancel]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hdj_le : d - j ≤ d := Nat.sub_le d j
  rw [conjReflect_coeff q hdj_le, show d - (d - j) = j by omega]
  rw [map_mul, map_pow, hz_conj]
  have hpow : z ^ (d - j) = z ^ d * (z⁻¹) ^ j := by
    have h1 : z ^ (d - j) * z ^ j = z ^ d := by
      rw [← pow_add, Nat.sub_add_cancel hj_le]
    have h2 : z ^ j * (z⁻¹) ^ j = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hz_ne, one_pow]
    calc
      z ^ (d - j) = z ^ (d - j) * (z ^ j * (z⁻¹) ^ j) := by rw [h2, mul_one]
      _ = (z ^ (d - j) * z ^ j) * (z⁻¹) ^ j := by ring
      _ = z ^ d * (z⁻¹) ^ j := by rw [h1]
  rw [hpow]
  ring

lemma eval_mul_conjReflect_on_unitCircle {d : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ d)
    {z : ℂ} (hz : ‖z‖ = 1) :
    q.eval z * (conjReflect d q).eval z = z ^ d * ((‖q.eval z‖ ^ 2 : ℝ) : ℂ) := by
  rw [eval_conjReflect_on_unitCircle hq hz]
  have hmul : q.eval z * starRingEnd ℂ (q.eval z) = ((‖q.eval z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc
    q.eval z * (z ^ d * starRingEnd ℂ (q.eval z))
      = z ^ d * (q.eval z * starRingEnd ℂ (q.eval z)) := by ring
    _ = z ^ d * ((‖q.eval z‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]

/-- **Fejér–Riesz Polynomial Autocorrelation Theorem**: for every nonzero complex polynomial
`p : ℂ[X]` with `‖p.leadingCoeff‖ = 1`, setting `d := p.natDegree` and
`G := conjOuterPoly d (fun j ↦ diskRoot (polyRoots p j))`,
`p * conjReflect d p = C (p.mahlerMeasure ^ 2) * (G * conjReflect d G)` in `ℂ[X]`. -/
theorem mul_conjReflect_eq_mahlerMeasure_sq_mul_conjOuterPoly {p : ℂ[X]}
    (hp : p ≠ 0) (hcd : ‖p.leadingCoeff‖ = 1) :
    let d : ℕ := p.natDegree
    let G : ℂ[X] := conjOuterPoly d (fun j ↦ diskRoot (polyRoots p j))
    p * conjReflect d p = C ((p.mahlerMeasure ^ 2 : ℝ) : ℂ) * (G * conjReflect d G) := by
  intro d G
  have hG_deg : G.natDegree ≤ d := by
    dsimp [G, conjOuterPoly]; exact natDegree_outerPoly_le d _
  refine eq_of_eval_eq_on_unitCircle fun z hz ↦ ?_
  simp only [eval_mul, eval_C]
  rw [eval_mul_conjReflect_on_unitCircle (le_refl d) hz,
    eval_mul_conjReflect_on_unitCircle hG_deg hz,
    norm_eval_eq_mahlerMeasure_mul_conjOuterPoly hp hcd hz]
  push_cast
  ring

/-! ## Section 2: Edge-gap autocorrelation congruence and universal `M ≥ φ` unbalanced exclusion -/

/-- **Edge-gap autocorrelation congruence (`ℂ[X]`)**: if `p : ℂ[X]` has degree `d ≥ 1`,
`‖p.leadingCoeff‖ = 1`, `1 ≤ k`, `2 * k < d`, and two-sided edge gap `k`, then
the outer factor `G = conjOuterPoly d (diskRoot ∘ polyRoots p)` satisfies:
1. `(G * conjReflect d G).coeff 0 = starRingEnd ℂ (G.coeff d)` and
   `((p.mahlerMeasure ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (G.coeff d) = p.coeff 0 * starRingEnd ℂ p.leadingCoeff`;
2. `(G * conjReflect d G).coeff m = 0` for all `1 ≤ m < k`;
3. `((p.mahlerMeasure ^ 2 : ℝ) : ℂ) * (G * conjReflect d G).coeff k =
   p.coeff 0 * starRingEnd ℂ (p.coeff (d - k)) + p.coeff k * starRingEnd ℂ p.leadingCoeff`. -/
theorem conjOuterPoly_mul_conjReflect_coeff_edgeGap {p : ℂ[X]}
    (hd : 1 ≤ p.natDegree) (hcd : ‖p.leadingCoeff‖ = 1)
    {k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k < p.natDegree)
    (hgap : ∀ i : ℕ, 1 ≤ i → i < k → p.coeff i = 0 ∧ p.coeff (p.natDegree - i) = 0) :
    let d : ℕ := p.natDegree
    let G : ℂ[X] := conjOuterPoly d (fun j ↦ diskRoot (polyRoots p j))
    (G * conjReflect d G).coeff 0 = starRingEnd ℂ (G.coeff d) ∧
      ((p.mahlerMeasure ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (G.coeff d) =
        p.coeff 0 * starRingEnd ℂ p.leadingCoeff ∧
      (∀ m : ℕ, 1 ≤ m → m < k → (G * conjReflect d G).coeff m = 0) ∧
      ((p.mahlerMeasure ^ 2 : ℝ) : ℂ) * (G * conjReflect d G).coeff k =
        p.coeff 0 * starRingEnd ℂ (p.coeff (d - k)) +
          p.coeff k * starRingEnd ℂ p.leadingCoeff := by
  intro d G
  have hp_ne : p ≠ 0 := fun h0 ↦ by simp [h0] at hd
  have hM_pos : 0 < p.mahlerMeasure := Polynomial.mahlerMeasure_pos_of_ne_zero hp_ne
  have hM2_ne : ((p.mahlerMeasure ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sq_pos_of_pos hM_pos).ne'
  have hFR : p * conjReflect d p =
      C ((p.mahlerMeasure ^ 2 : ℝ) : ℂ) * (G * conjReflect d G) :=
    mul_conjReflect_eq_mahlerMeasure_sq_mul_conjOuterPoly hp_ne hcd
  have hG0 : G.coeff 0 = 1 := by
    dsimp [G, conjOuterPoly]; exact outerPoly_coeff_zero d _
  have hGG0 : (G * conjReflect d G).coeff 0 = starRingEnd ℂ (G.coeff d) := by
    rw [Polynomial.mul_coeff_zero, hG0, one_mul, conjReflect_coeff G (Nat.zero_le d), Nat.sub_zero]
  have hpp0 : (p * conjReflect d p).coeff 0 = p.coeff 0 * starRingEnd ℂ p.leadingCoeff := by
    rw [Polynomial.mul_coeff_zero, conjReflect_coeff p (Nat.zero_le d), Nat.sub_zero]
    rfl
  have hrel0 : ((p.mahlerMeasure ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (G.coeff d) =
      p.coeff 0 * starRingEnd ℂ p.leadingCoeff := by
    have hc := congr_arg (fun q : ℂ[X] ↦ q.coeff 0) hFR
    rw [Polynomial.coeff_C_mul, hGG0, hpp0] at hc
    exact hc.symm
  have hgap_cr : ∀ i : ℕ, 1 ≤ i → i < k → (conjReflect d p).coeff i = 0 := by
    intro i hi1 hik
    rw [conjReflect_coeff p (by omega : i ≤ d), (hgap i hi1 hik).2, map_zero]
  have hlt : ∀ m : ℕ, 1 ≤ m → m < k → (G * conjReflect d G).coeff m = 0 := by
    intro m hm1 hmk
    have hc := congr_arg (fun q : ℂ[X] ↦ q.coeff m) hFR
    rw [Polynomial.coeff_C_mul] at hc
    have hpp_m : (p * conjReflect d p).coeff m = 0 := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ p.coeff i * (conjReflect d p).coeff j) m]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · rw [Nat.sub_zero, hgap_cr m hm1 hmk, mul_zero]
      · rw [(hgap i hi_pos (hi_le.trans_lt hmk)).1, zero_mul]
    rw [hpp_m] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left hM2_ne
  have hk_eq : ((p.mahlerMeasure ^ 2 : ℝ) : ℂ) * (G * conjReflect d G).coeff k =
      p.coeff 0 * starRingEnd ℂ (p.coeff (d - k)) +
        p.coeff k * starRingEnd ℂ p.leadingCoeff := by
    have hc := congr_arg (fun q : ℂ[X] ↦ q.coeff k) hFR
    rw [Polynomial.coeff_C_mul] at hc
    rw [← hc, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ p.coeff i * (conjReflect d p).coeff j) k]
    have hpair : ({0, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Finset.mem_range.mpr (by omega)
      · rcases Finset.mem_singleton.mp hi' with rfl
        exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hpair]
    · rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ k)]
      simp only [Nat.sub_zero, Nat.sub_self,
        conjReflect_coeff p (by omega : k ≤ d), conjReflect_coeff p (Nat.zero_le d)]
      rfl
    · intro i hi hnot
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hi0 : i ≠ 0 := fun h0 ↦ hnot (by simp [h0])
      have hik : i ≠ k := fun hk ↦ hnot (by simp [hk])
      rw [(hgap i (by omega) (by omega)).1, zero_mul]
  exact ⟨hGG0, hrel0, hlt, hk_eq⟩

/-- **Universal `M(P₀) ≥ φ` exclusion for all unbalanced two-sided edge gaps (`2 * k < d`)**:
every integer polynomial `P₀ : ℤ[X]` with `|P₀.coeff 0| = 1`, `|P₀.leadingCoeff| = 1`, two-sided
edge gap `1 ≤ k` (`2 * k < P₀.natDegree`, `P₀.coeff k ≠ 0 ∨ P₀.coeff (P₀.natDegree - k) ≠ 0`),
and `Real.goldenRatio ≤ (P₀.map (Int.castRingHom ℂ)).mahlerMeasure` satisfies the strict inequality
`intHigherMahlerMeasure 2 (X^2 - X - 1) < intHigherMahlerMeasure 2 P₀`. -/
theorem intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_goldenRatio_le_mahlerMeasure
    {P₀ : ℤ[X]} (hc0 : |P₀.coeff 0| = 1) (hcd : |P₀.leadingCoeff| = 1)
    {k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k < P₀.natDegree)
    (hne : P₀.coeff k ≠ 0 ∨ P₀.coeff (P₀.natDegree - k) ≠ 0)
    (hgap : ∀ i : ℕ, 1 ≤ i → i < k → P₀.coeff i = 0 ∧ P₀.coeff (P₀.natDegree - i) = 0)
    (hφ_le : Real.goldenRatio ≤ (P₀.map (Int.castRingHom ℂ)).mahlerMeasure) :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) < intHigherMahlerMeasure 2 P₀ := by
  set d : ℕ := P₀.natDegree
  set N_k : ℤ := P₀.coeff 0 * P₀.coeff k + P₀.leadingCoeff * P₀.coeff (d - k)
  by_cases hNk : N_k = 0
  · -- When `N_k = 0`, `a = -b ≠ 0`, so `|a - b| = 2 |a| ≥ 2`.
    have hdiff2 : 2 ≤ |P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (d - k)| := by
      have ha_eq : P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (d - k) =
          2 * (P₀.coeff 0 * P₀.coeff k) := by
        dsimp [N_k] at hNk; omega
      have hb_eq : P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (d - k) =
          -(2 * (P₀.leadingCoeff * P₀.coeff (d - k))) := by
        dsimp [N_k] at hNk; omega
      rcases hne with hck | hcdk
      · rw [ha_eq, abs_mul, abs_mul, hc0, one_mul, show |(2 : ℤ)| = 2 by norm_num]
        have h1 : 1 ≤ |P₀.coeff k| := Int.one_le_abs hck
        omega
      · rw [hb_eq, abs_neg, abs_mul, abs_mul, hcd, one_mul, show |(2 : ℤ)| = 2 by norm_num]
        have h1 : 1 ≤ |P₀.coeff (d - k)| := Int.one_le_abs hcdk
        omega
    exact intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_two_le_edge_diff
      hc0 hcd hk1 h2k hgap hdiff2
  · -- When `N_k ≠ 0`, `(G * G*).coeff k ≠ 0`, which rules out binomial collapse at `M = φ`.
    let p : ℂ[X] := P₀.map (Int.castRingHom ℂ)
    have hdeg_p : p.natDegree = d := P₀.natDegree_map_eq_of_injective Int.cast_injective
    have hdeg_p1 : 1 ≤ p.natDegree := by omega
    have hp_ne : p ≠ 0 := fun h0 ↦ by simp [h0] at hdeg_p; omega
    have hp_c0 : ‖p.coeff 0‖ = 1 := by
      dsimp [p]; rw [Polynomial.coeff_map]
      change ‖(P₀.coeff 0 : ℂ)‖ = 1
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs, hc0]
      norm_num
    have hp_cd : ‖p.leadingCoeff‖ = 1 := by
      have hlc : p.leadingCoeff = (P₀.leadingCoeff : ℂ) :=
        Polynomial.leadingCoeff_map_of_injective Int.cast_injective P₀
      rw [hlc, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs, hcd]
      norm_num
    set M : ℝ := p.mahlerMeasure
    have hM_gt1 : 1 < M := Real.one_lt_goldenRatio.trans_le hφ_le
    have hM_pos : 0 < M := zero_lt_one.trans hM_gt1
    have hlogφ_le : Real.log Real.goldenRatio ≤ p.logMahlerMeasure := by
      rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
      exact Real.log_le_log Real.goldenRatio_pos hφ_le
    let lam : Fin p.natDegree → ℂ := fun j ↦ diskRoot (polyRoots p j)
    have hlam_le1 : ∀ j : Fin p.natDegree, ‖lam j‖ ≤ 1 := fun j ↦ norm_diskRoot_le_one _
    set ρ : ℝ := ∏ j : Fin p.natDegree, ‖lam j‖
    have hρ_id : ρ * M ^ 2 = 1 := by
      have hid := prod_norm_diskRoot_polyRoots_mul_mahlerMeasure_sq hp_ne
      rwa [hp_cd, hp_c0, one_mul] at hid
    have hρ_eq : ρ = (M ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left hρ_id
    have hexp_eq_ρ2 : Real.exp (-4 * p.logMahlerMeasure) = ρ ^ 2 := by
      rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, hρ_eq]
      have h1 : -4 * Real.log M = (4 : ℕ) * (-Real.log M) := by push_cast; ring
      rw [h1, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hM_pos]
      ring
    have houter_ge : realDilog (ρ ^ 2) ≤ outerPowerSumEnergy p.natDegree lam :=
      outerPowerSumEnergy_ge_realDilog hdeg_p1 hlam_le1
    have hvar : intHigherMahlerMeasure 2 P₀ =
        p.logMahlerMeasure ^ 2 + (1 / 2) * outerPowerSumEnergy p.natDegree lam :=
      higherMahlerMeasure_two_eq_add_half_outerPowerSumEnergy hp_ne
    have hgold_env : intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) =
        mahlerDilogEnvelope (Real.log Real.goldenRatio) := by
      rw [intHigherMahlerMeasure_two_X_sq_sub_X_sub_one, mahlerDilogEnvelope]
      have hexpφ : Real.exp (-4 * Real.log Real.goldenRatio) = Real.goldenRatio⁻¹ ^ 4 := by
        have h1 : -4 * Real.log Real.goldenRatio = (4 : ℕ) * (-Real.log Real.goldenRatio) := by
          push_cast; ring
        rw [h1, Real.exp_nat_mul, Real.exp_neg, Real.exp_log Real.goldenRatio_pos]
      rw [hexpφ]
    have hmono_base : mahlerDilogEnvelope (Real.log Real.goldenRatio) +
        (p.logMahlerMeasure - Real.log Real.goldenRatio) ^ 2 ≤
        p.logMahlerMeasure ^ 2 + (1 / 2) * realDilog (ρ ^ 2) := by
      have hm := mahlerDilogEnvelope_golden_add_sq_le hlogφ_le
      have hrhs : mahlerDilogEnvelope p.logMahlerMeasure =
          p.logMahlerMeasure ^ 2 + (1 / 2) * realDilog (ρ ^ 2) := by
        rw [mahlerDilogEnvelope, hexp_eq_ρ2]
      rwa [hrhs] at hm
    rcases lt_or_eq_of_le hφ_le with hφ_lt_M | hM_eq_φ
    · have hlog_lt : Real.log Real.goldenRatio < p.logMahlerMeasure := by
        rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
        exact Real.log_lt_log Real.goldenRatio_pos hφ_lt_M
      have hsq_pos : 0 < (p.logMahlerMeasure - Real.log Real.goldenRatio) ^ 2 :=
        sq_pos_of_pos (sub_pos.mpr hlog_lt)
      rw [hgold_env, hvar]
      linarith
    · rcases lt_or_eq_of_le houter_ge with houter_lt | houter_eq
      · rw [hgold_env, hvar]
        linarith [sq_nonneg (p.logMahlerMeasure - Real.log Real.goldenRatio)]
      · exfalso
        have hρ_pos : 0 < ρ := by rw [hρ_eq]; positivity
        have hρ_lt1 : ρ < 1 := by
          rw [hρ_eq]
          exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hM_gt1 two_ne_zero)
        have hmem : lam ∈ outerDomain p.natDegree ρ := ⟨hlam_le1, rfl⟩
        have hmin : ∀ μ ∈ outerDomain p.natDegree ρ,
            outerPowerSumEnergy p.natDegree lam ≤ outerPowerSumEnergy p.natDegree μ := by
          intro μ hμ
          rw [← houter_eq, ← hμ.2]
          exact outerPowerSumEnergy_ge_realDilog hdeg_p1 hμ.1
        obtain ⟨_, hbinom⟩ := minimizer_outerPoly_eq_binomial hdeg_p1 hρ_pos hρ_lt1 hmem hmin
        let G : ℂ[X] := conjOuterPoly p.natDegree lam
        have hG_binom : G = 1 + C (starRingEnd ℂ ((outerPoly p.natDegree lam).coeff p.natDegree)) *
            X ^ p.natDegree := by
          have hmap : G = (outerPoly p.natDegree lam).map (starRingEnd ℂ) := by
            simp [G, conjOuterPoly, outerPoly, Polynomial.map_prod]
          conv_lhs => rw [hmap, hbinom]
          simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
            Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
        have hG_inter : ∀ j : ℕ, 1 ≤ j → j < p.natDegree → G.coeff j = 0 := by
          intro j hj1 hjd
          rw [hG_binom, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow]
          have hj0 : j ≠ 0 := by omega
          have hjne : j ≠ p.natDegree := by omega
          simp [hj0, hjne]
        have hGG_k_zero : (G * conjReflect p.natDegree G).coeff k = 0 := by
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j ↦ G.coeff i * (conjReflect p.natDegree G).coeff j) k]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rcases Nat.eq_zero_or_pos i with rfl | hi_pos
          · rw [Nat.sub_zero, conjReflect_coeff G (by omega : k ≤ p.natDegree),
              hG_inter (p.natDegree - k) (by omega) (by omega), (starRingEnd ℂ).map_zero, mul_zero]
          · rw [hG_inter i hi_pos (by omega), zero_mul]
        have hp_gap : ∀ i : ℕ, 1 ≤ i → i < k →
            p.coeff i = 0 ∧ p.coeff (p.natDegree - i) = 0 := by
          intro i hi1 hik
          obtain ⟨h1, h2⟩ := hgap i hi1 hik
          rw [hdeg_p]
          dsimp [p]
          simp [Polynomial.coeff_map, h1, h2]
        have h2k_p : 2 * k < p.natDegree := by omega
        obtain ⟨_, _, _, hk_eq⟩ :=
          conjOuterPoly_mul_conjReflect_coeff_edgeGap hdeg_p1 hp_cd hk1 h2k_p hp_gap
        change ((M ^ 2 : ℝ) : ℂ) * (G * conjReflect p.natDegree G).coeff k = _ at hk_eq
        rw [hGG_k_zero, mul_zero] at hk_eq
        have hrhs_int : p.coeff 0 * starRingEnd ℂ (p.coeff (p.natDegree - k)) +
            p.coeff k * starRingEnd ℂ p.leadingCoeff =
              ((P₀.coeff 0 * P₀.coeff (d - k) + P₀.coeff k * P₀.leadingCoeff : ℤ) : ℂ) := by
          rw [hdeg_p]
          have hlc : p.leadingCoeff = (P₀.leadingCoeff : ℂ) :=
            Polynomial.leadingCoeff_map_of_injective Int.cast_injective P₀
          rw [hlc]
          dsimp [p]
          simp only [Polynomial.coeff_map, eq_intCast, map_intCast]
          push_cast; ring
        rw [hrhs_int] at hk_eq
        have hsum_zero : P₀.coeff 0 * P₀.coeff (d - k) + P₀.coeff k * P₀.leadingCoeff = 0 := by
          exact_mod_cast hk_eq.symm
        have hc0_sq : P₀.coeff 0 * P₀.coeff 0 = 1 := by
          rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hc0 with h | h <;> simp [h]
        have hcd_sq : P₀.leadingCoeff * P₀.leadingCoeff = 1 := by
          rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hcd with h | h <;> simp [h]
        have hNk_eq : N_k = (P₀.coeff 0 * P₀.leadingCoeff) *
            (P₀.coeff 0 * P₀.coeff (d - k) + P₀.coeff k * P₀.leadingCoeff) := by
          dsimp [N_k]
          calc
            P₀.coeff 0 * P₀.coeff k + P₀.leadingCoeff * P₀.coeff (d - k)
              = (P₀.leadingCoeff * P₀.leadingCoeff) * (P₀.coeff 0 * P₀.coeff k) +
                  (P₀.coeff 0 * P₀.coeff 0) * (P₀.leadingCoeff * P₀.coeff (d - k)) := by
                  rw [hcd_sq, hc0_sq, one_mul, one_mul]
            _ = (P₀.coeff 0 * P₀.leadingCoeff) *
                  (P₀.coeff 0 * P₀.coeff (d - k) + P₀.coeff k * P₀.leadingCoeff) := by ring
        rw [hsum_zero, mul_zero] at hNk_eq
        exact hNk hNk_eq

/-! ## Section 3: Schur–Geronimus degree deflation `schurDeflate` and exact reconstruction -/

/-- The Schur–Geronimus deflated polynomial
`Q₀(X) = (1 - ‖G.coeff d‖^2)⁻¹ • (G(X) - C (G.coeff d) * (conjReflect d G)(X))` of degree
at most `d - 1`. -/
noncomputable def schurDeflate (d : ℕ) (G : ℂ[X]) : ℂ[X] :=
  C (((1 - ‖G.coeff d‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (G - C (G.coeff d) * conjReflect d G)

lemma schurDeflate_coeff_zero {d : ℕ} {G : ℂ[X]} (hG0 : G.coeff 0 = 1) (hrho : ‖G.coeff d‖ < 1) :
    (schurDeflate d G).coeff 0 = 1 := by
  have h1_pos : (0 : ℝ) < 1 - ‖G.coeff d‖ ^ 2 := by
    nlinarith [hrho, norm_nonneg (G.coeff d)]
  have h1_ne : ((1 - ‖G.coeff d‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast h1_pos.ne'
  dsimp [schurDeflate]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    conjReflect_coeff G (Nat.zero_le d), Nat.sub_zero, hG0,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_inv]
  have hsub : (1 : ℂ) - ((‖G.coeff d‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖G.coeff d‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsub, inv_mul_cancel₀ h1_ne]

lemma natDegree_schurDeflate_le {d : ℕ} (hd : 1 ≤ d) {G : ℂ[X]}
    (hdeg : G.natDegree ≤ d) (hG0 : G.coeff 0 = 1) :
    (schurDeflate d G).natDegree ≤ d - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
  dsimp [schurDeflate]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  by_cases hNd : N = d
  · subst hNd
    rw [conjReflect_coeff G (le_refl N), Nat.sub_self, hG0, map_one, mul_one, sub_self, mul_zero]
  · have hgt : d < N := by omega
    have hcr : (conjReflect d G).natDegree ≤ d := natDegree_conjReflect_le hdeg
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hcr.trans_lt hgt), mul_zero, sub_self, mul_zero]

/-- **Exact Schur–Geronimus reconstruction**: for every `G : ℂ[X]` with `1 ≤ d`, `G.natDegree ≤ d`,
`G.coeff 0 = 1`, and `‖G.coeff d‖ < 1`, setting `Q₀ := schurDeflate d G`,
`G = Q₀ + C (G.coeff d) * X * conjReflect (d - 1) Q₀` and
`conjReflect d G = C (starRingEnd ℂ (G.coeff d)) * Q₀ + X * conjReflect (d - 1) Q₀`. -/
theorem eq_schurDeflate_add_C_mul_X_mul_conjReflect {d : ℕ} (hd : 1 ≤ d) {G : ℂ[X]}
    (hdeg : G.natDegree ≤ d) (hG0 : G.coeff 0 = 1) (hrho : ‖G.coeff d‖ < 1) :
    let Q₀ : ℂ[X] := schurDeflate d G
    G = Q₀ + C (G.coeff d) * X * conjReflect (d - 1) Q₀ ∧
      conjReflect d G = C (starRingEnd ℂ (G.coeff d)) * Q₀ + X * conjReflect (d - 1) Q₀ := by
  intro Q₀
  have hQ_deg : Q₀.natDegree ≤ d - 1 := natDegree_schurDeflate_le hd hdeg hG0
  have hQcr_deg : (conjReflect (d - 1) Q₀).natDegree ≤ d - 1 := natDegree_conjReflect_le hQ_deg
  have hcrG_deg : (conjReflect d G).natDegree ≤ d := natDegree_conjReflect_le hdeg
  have h1_pos : (0 : ℝ) < 1 - ‖G.coeff d‖ ^ 2 := by
    nlinarith [hrho, norm_nonneg (G.coeff d)]
  have h1_ne : (1 - ‖G.coeff d‖ ^ 2 : ℝ) ≠ 0 := h1_pos.ne'
  have h1_neC : ((1 - ‖G.coeff d‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1_ne
  have hgd_norm : G.coeff d * starRingEnd ℂ (G.coeff d) = ((‖G.coeff d‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hshift_coeff : ∀ m : ℕ,
      (X * conjReflect (d - 1) Q₀).coeff m =
        if m = 0 then 0
        else if m ≤ d then
          (((1 - ‖G.coeff d‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) *
            ((conjReflect d G).coeff m - starRingEnd ℂ (G.coeff d) * G.coeff m)
        else 0 := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · have hm0 : m ≠ 0 := hm_pos.ne'
      simp only [hm0, ↓reduceIte]
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      rw [mul_comm X, Polynomial.coeff_mul_X]
      by_cases hle : r + 1 ≤ d
      · simp only [hle, ↓reduceIte]
        have hr_le : r ≤ d - 1 := by omega
        rw [conjReflect_coeff Q₀ hr_le]
        dsimp [Q₀, schurDeflate]
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          conjReflect_coeff G (by omega : d - 1 - r ≤ d),
          conjReflect_coeff G hle,
          show d - (d - 1 - r) = r + 1 by omega,
          show d - (r + 1) = d - 1 - r by omega]
        simp only [map_mul, map_sub, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
          RingHom.id_apply]
      · simp only [hle, ↓reduceIte]
        have hgt : d - 1 < r := by omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (hQcr_deg.trans_lt hgt)
  constructor
  · ext m
    rw [Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, hshift_coeff m]
    by_cases hm0 : m = 0
    · subst hm0
      have hQ0 : Q₀.coeff 0 = 1 := schurDeflate_coeff_zero hG0 hrho
      simp only [↓reduceIte, mul_zero, add_zero, hG0, hQ0]
    · simp only [hm0, ↓reduceIte]
      by_cases hm_le : m ≤ d
      · simp only [hm_le, ↓reduceIte]
        dsimp [Q₀, schurDeflate]
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Complex.ofReal_inv]
        have hcalc : (G.coeff m - G.coeff d * (conjReflect d G).coeff m) +
            G.coeff d * ((conjReflect d G).coeff m - starRingEnd ℂ (G.coeff d) * G.coeff m) =
              ((1 - ‖G.coeff d‖ ^ 2 : ℝ) : ℂ) * G.coeff m := by
          calc
            (G.coeff m - G.coeff d * (conjReflect d G).coeff m) +
                G.coeff d * ((conjReflect d G).coeff m - starRingEnd ℂ (G.coeff d) * G.coeff m)
              = (1 - G.coeff d * starRingEnd ℂ (G.coeff d)) * G.coeff m := by ring
            _ = ((1 - ‖G.coeff d‖ ^ 2 : ℝ) : ℂ) * G.coeff m := by
                rw [hgd_norm]; push_cast; ring
        calc
          G.coeff m = (((1 - ‖G.coeff d‖ ^ 2 : ℝ) : ℂ)⁻¹) *
              (((1 - ‖G.coeff d‖ ^ 2 : ℝ) : ℂ) * G.coeff m) := by
              rw [inv_mul_cancel_left₀ h1_neC]
          _ = (((1 - ‖G.coeff d‖ ^ 2 : ℝ) : ℂ)⁻¹) *
                (G.coeff m - G.coeff d * (conjReflect d G).coeff m) +
              G.coeff d * ((((1 - ‖G.coeff d‖ ^ 2 : ℝ) : ℂ)⁻¹) *
                ((conjReflect d G).coeff m - starRingEnd ℂ (G.coeff d) * G.coeff m)) := by
              rw [← hcalc]; ring
      · simp only [hm_le, ↓reduceIte, mul_zero, add_zero]
        have hgt : d < m := Nat.lt_of_not_ge hm_le
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt ((hQ_deg.trans (Nat.sub_le d 1)).trans_lt hgt)]
  · ext m
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hshift_coeff m]
    by_cases hm0 : m = 0
    · subst hm0
      have hQ0 : Q₀.coeff 0 = 1 := schurDeflate_coeff_zero hG0 hrho
      simp only [↓reduceIte, add_zero, conjReflect_coeff G (Nat.zero_le d), Nat.sub_zero,
        hQ0, mul_one]
    · simp only [hm0, ↓reduceIte]
      by_cases hm_le : m ≤ d
      · simp only [hm_le, ↓reduceIte]
        dsimp [Q₀, schurDeflate]
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Complex.ofReal_inv]
        have hcalc : starRingEnd ℂ (G.coeff d) *
              (G.coeff m - G.coeff d * (conjReflect d G).coeff m) +
            ((conjReflect d G).coeff m - starRingEnd ℂ (G.coeff d) * G.coeff m) =
              ((1 - ‖G.coeff d‖ ^ 2 : ℝ) : ℂ) * (conjReflect d G).coeff m := by
          calc
            starRingEnd ℂ (G.coeff d) *
                (G.coeff m - G.coeff d * (conjReflect d G).coeff m) +
              ((conjReflect d G).coeff m - starRingEnd ℂ (G.coeff d) * G.coeff m)
              = (1 - G.coeff d * starRingEnd ℂ (G.coeff d)) * (conjReflect d G).coeff m := by ring
            _ = ((1 - ‖G.coeff d‖ ^ 2 : ℝ) : ℂ) * (conjReflect d G).coeff m := by
                rw [hgd_norm]; push_cast; ring
        calc
          (conjReflect d G).coeff m = (((1 - ‖G.coeff d‖ ^ 2 : ℝ) : ℂ)⁻¹) *
              (((1 - ‖G.coeff d‖ ^ 2 : ℝ) : ℂ) * (conjReflect d G).coeff m) := by
              rw [inv_mul_cancel_left₀ h1_neC]
          _ = starRingEnd ℂ (G.coeff d) * ((((1 - ‖G.coeff d‖ ^ 2 : ℝ) : ℂ)⁻¹) *
                (G.coeff m - G.coeff d * (conjReflect d G).coeff m)) +
              (((1 - ‖G.coeff d‖ ^ 2 : ℝ) : ℂ)⁻¹) *
                ((conjReflect d G).coeff m - starRingEnd ℂ (G.coeff d) * G.coeff m) := by
              rw [← hcalc]; ring
      · simp only [hm_le, ↓reduceIte, add_zero]
        have hgt : d < m := Nat.lt_of_not_ge hm_le
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hcrG_deg.trans_lt hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt ((hQ_deg.trans (Nat.sub_le d 1)).trans_lt hgt),
          mul_zero]

/-- Strict unit-circle lower bound for `schurDeflate d G`: for `‖G.coeff d‖ < 1` and `‖z‖ = 1`,
`‖G.eval z‖ ≤ (1 + ‖G.coeff d‖) * ‖(schurDeflate d G).eval z‖`. In particular, if `G` has no zeros
on the unit circle, neither does `schurDeflate d G`. -/
lemma norm_eval_le_one_add_mul_norm_schurDeflate_on_unitCircle {d : ℕ} {G : ℂ[X]}
    (hdeg : G.natDegree ≤ d) (hrho : ‖G.coeff d‖ < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖G.eval z‖ ≤ (1 + ‖G.coeff d‖) * ‖(schurDeflate d G).eval z‖ := by
  set ρ : ℝ := ‖G.coeff d‖
  have hρ_nonneg : 0 ≤ ρ := norm_nonneg _
  have h1_pos : 0 < 1 - ρ ^ 2 := by nlinarith
  have hcr_norm : ‖(conjReflect d G).eval z‖ = ‖G.eval z‖ := by
    rw [eval_conjReflect_on_unitCircle hdeg hz, norm_mul, norm_pow, hz, one_pow, one_mul,
      RingHomIsometric.norm_map]
  have hschur_ev : (schurDeflate d G).eval z =
      (((1 - ρ ^ 2)⁻¹ : ℝ) : ℂ) * (G.eval z - G.coeff d * (conjReflect d G).eval z) := by
    dsimp [schurDeflate, ρ]
    simp only [eval_mul, eval_sub, eval_C]
  have hnorm_ev : ‖(schurDeflate d G).eval z‖ =
      (1 - ρ ^ 2)⁻¹ * ‖G.eval z - G.coeff d * (conjReflect d G).eval z‖ := by
    rw [hschur_ev, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr h1_pos)]
  have hdiff_ge : (1 - ρ) * ‖G.eval z‖ ≤ ‖G.eval z - G.coeff d * (conjReflect d G).eval z‖ := by
    have htri := norm_sub_norm_le (G.eval z) (G.coeff d * (conjReflect d G).eval z)
    rw [norm_mul, hcr_norm] at htri
    dsimp [ρ]; linarith
  rw [hnorm_ev]
  have hfac : (1 + ρ) * ((1 - ρ ^ 2)⁻¹ * (1 - ρ)) = 1 := by
    have hsub : 1 - ρ ^ 2 = (1 + ρ) * (1 - ρ) := by ring
    rw [hsub]
    field_simp [(by linarith : 1 + ρ ≠ 0), (by linarith : 1 - ρ ≠ 0)]
  calc
    ‖G.eval z‖ = ((1 + ρ) * ((1 - ρ ^ 2)⁻¹ * (1 - ρ))) * ‖G.eval z‖ := by rw [hfac, one_mul]
    _ = (1 + ρ) * ((1 - ρ ^ 2)⁻¹ * ((1 - ρ) * ‖G.eval z‖)) := by ring
    _ ≤ (1 + ρ) * ((1 - ρ ^ 2)⁻¹ * ‖G.eval z - G.coeff d * (conjReflect d G).eval z‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdiff_ge (inv_pos.mpr h1_pos).le) (by linarith)

/-! ## Section 4: Sharp even-moment transfer and conditional master Remark 17 reduction -/

/-- **Sharp even-moment transfer (`m_2 ⟹ m_{2h}`)**: any polynomial `P : ℤ[X]` satisfying
`intHigherMahlerMeasure 2 (X^2 - X - 1) ≤ intHigherMahlerMeasure 2 P` satisfies
`(intHigherMahlerMeasure 2 (X^2 - X - 1)) ^ h ≤ intHigherMahlerMeasure (2 * h) P` for every
`1 ≤ h`. -/
theorem intHigherMahlerMeasure_even_ge_golden_pow_of_two_ge {P : ℤ[X]}
    (h2 : intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) ≤ intHigherMahlerMeasure 2 P)
    {h : ℕ} (hh : 1 ≤ h) :
    (intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X])) ^ h ≤
      intHigherMahlerMeasure (2 * h) P := by
  have hnonneg : 0 ≤ intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) := by
    have hc : 0 ≤ cStar := (by positivity : (0 : ℝ) ≤ 252 / 1000).trans cStar_gt_rational.le
    exact hc.trans (cStar_le_intHigherMahlerMeasure_two not_isMonomialPoly_X_sq_sub_X_sub_one)
  exact (pow_le_pow_left₀ hnonneg h2 h).trans
    (higherMahlerMeasure_two_pow_le (P.map (Int.castRingHom ℂ)) hh)

/-- **Strict even-moment transfer (`m_2(X^2 - X - 1) < m_2(P) ⟹ m_2(X^2 - X - 1)^h < m_{2h}(P)`)**
for every `1 ≤ h`. -/
theorem intHigherMahlerMeasure_even_gt_golden_pow_of_two_gt {P : ℤ[X]}
    (h2 : intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) < intHigherMahlerMeasure 2 P)
    {h : ℕ} (hh : 1 ≤ h) :
    (intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X])) ^ h <
      intHigherMahlerMeasure (2 * h) P := by
  have hpos : 0 < intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) := by
    have hc : 0 < cStar := (by positivity : (0 : ℝ) < 252 / 1000).trans cStar_gt_rational
    exact hc.trans_le (cStar_le_intHigherMahlerMeasure_two not_isMonomialPoly_X_sq_sub_X_sub_one)
  have hne0 : h ≠ 0 := by omega
  exact (pow_lt_pow_left₀ h2 hpos.le hne0).trans_le
    (higherMahlerMeasure_two_pow_le (P.map (Int.castRingHom ℂ)) hh)

/-- **Master Reduction of Lalín & Sinha (2011), Remark 17 to the Subgolden Unbalanced Window**:
assuming `m_2(X^2 - X - 1) < m_2(P₀)` holds for integer polynomials `P₀ : ℤ[X]` in the single
subgolden unbalanced window
(`|P₀.coeff 0| = |P₀.leadingCoeff| = 1`, `1 < M(P₀) < φ`, `1 ≤ k`, `2 * k < P₀.natDegree`,
two-sided edge gap `k`, `|c_0 c_k - c_d c_{d-k}| ≤ 1`, and `1 ≤ |c_0 c_k + c_d c_{d-k}|`),
every non-monomial integer polynomial `P : ℤ[X]` satisfies
`intHigherMahlerMeasure 2 (X^2 - X - 1) ≤ intHigherMahlerMeasure 2 P`, with equality if and only if
`P = C ε₁ * (X^(2*k) + C ε₂ * X^k - 1) * X^m` for some `m : ℕ`, `1 ≤ k`, and `ε₁, ε₂ ∈ {1, -1}`. -/
theorem intHigherMahlerMeasure_two_of_subgolden_unbalanced_bound
    (hsub : ∀ {P₀ : ℤ[X]} {k : ℕ},
      |P₀.coeff 0| = 1 →
      |P₀.leadingCoeff| = 1 →
      1 < (P₀.map (Int.castRingHom ℂ)).mahlerMeasure →
      (P₀.map (Int.castRingHom ℂ)).mahlerMeasure < Real.goldenRatio →
      1 ≤ k →
      2 * k < P₀.natDegree →
      (∀ i : ℕ, 1 ≤ i → i < k → P₀.coeff i = 0 ∧ P₀.coeff (P₀.natDegree - i) = 0) →
      |P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)| ≤ 1 →
      1 ≤ |P₀.coeff 0 * P₀.coeff k + P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)| →
      intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) < intHigherMahlerMeasure 2 P₀)
    {P : ℤ[X]} (hP : ¬ IsMonomialPoly P) :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) ≤ intHigherMahlerMeasure 2 P ∧
      (intHigherMahlerMeasure 2 P = intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) ↔
        ∃ (m k : ℕ) (ε₁ ε₂ : ℤ),
          1 ≤ k ∧ (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
          P = C ε₁ * (X ^ (2 * k) + C ε₂ * X ^ k - 1) * X ^ m) := by
  -- First prove the backwards direction of equality independently via `intHigherMahlerMeasure_two_golden_family`.
  have hgolden_eq : ∀ (m k : ℕ) (ε₁ ε₂ : ℤ),
      1 ≤ k → (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
      intHigherMahlerMeasure 2 (C ε₁ * (X ^ (2 * k) + C ε₂ * X ^ k - 1) * X ^ m) =
        intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) :=
    fun m k ε₁ ε₂ hk1 hε₁ hε₂ ↦ intHigherMahlerMeasure_two_golden_family hk1 hε₁ hε₂
  obtain ⟨P₀, r, hP_fac, hd1, hlead_ne, hconst_ne⟩ := exists_factor_X_pow_of_not_isMonomialPoly hP
  have hm2_P : intHigherMahlerMeasure 2 P = intHigherMahlerMeasure 2 P₀ := by
    rw [hP_fac, intHigherMahlerMeasure_mul_X_pow]
  -- Helper: whenever `m_2(X^2 - X - 1) < m_2(P₀)`, we get both `≤` and impossibility of equality.
  suffices hP₀_res :
      intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) < intHigherMahlerMeasure 2 P₀ ∨
        (intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) ≤ intHigherMahlerMeasure 2 P₀ ∧
          (intHigherMahlerMeasure 2 P₀ = intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) ↔
            ∃ (k : ℕ) (ε₁ ε₂ : ℤ), 1 ≤ k ∧ (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
              P₀ = C ε₁ * (X ^ (2 * k) + C ε₂ * X ^ k - 1))) by
    rcases hP₀_res with hstrict | ⟨hle, heq_iff⟩
    · refine ⟨hm2_P ▸ hstrict.le, ?_⟩
      constructor
      · intro heq
        rw [hm2_P] at heq
        exact absurd heq hstrict.ne'
      · rintro ⟨m, k, ε₁, ε₂, hk1, hε₁, hε₂, hP_eq⟩
        rw [hP_eq]
        exact hgolden_eq m k ε₁ ε₂ hk1 hε₁ hε₂
    · refine ⟨hm2_P ▸ hle, ?_⟩
      constructor
      · intro heq
        rw [hm2_P] at heq
        obtain ⟨k, ε₁, ε₂, hk1, hε₁, hε₂, hP₀_eq⟩ := heq_iff.mp heq
        exact ⟨r, k, ε₁, ε₂, hk1, hε₁, hε₂, by rw [hP_fac, hP₀_eq]⟩
      · rintro ⟨m, k, ε₁, ε₂, hk1, hε₁, hε₂, hP_eq⟩
        rw [hP_eq]
        exact hgolden_eq m k ε₁ ε₂ hk1 hε₁ hε₂
  -- Now classify `P₀` (`1 ≤ P₀.natDegree`, `P₀.leadingCoeff ≠ 0`, `P₀.coeff 0 ≠ 0`).
  let p : ℂ[X] := P₀.map (Int.castRingHom ℂ)
  have hdeg_p : p.natDegree = P₀.natDegree := P₀.natDegree_map_eq_of_injective Int.cast_injective
  have hp_ne : p ≠ 0 := fun h0 ↦ by simp [h0] at hdeg_p; omega
  -- Branch 1: `2 ≤ |P₀.coeff 0|` or `2 ≤ |P₀.leadingCoeff|` gives `2 ≤ M(p)`.
  by_cases hend2 : 2 ≤ |P₀.coeff 0| ∨ 2 ≤ |P₀.leadingCoeff|
  · left
    have h2_le_M : (2 : ℝ) ≤ p.mahlerMeasure := by
      rcases hend2 with hc0_2 | hcd_2
      · have hle := norm_coeff_zero_le_mahlerMeasure p
        have hc0_norm : (2 : ℝ) ≤ ‖p.coeff 0‖ := by
          dsimp [p]; rw [Polynomial.coeff_map]
          change (2 : ℝ) ≤ ‖(P₀.coeff 0 : ℂ)‖
          rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs]
          exact_mod_cast hc0_2
        exact hc0_norm.trans hle
      · have hle := norm_leadingCoeff_le_mahlerMeasure p
        have hcd_norm : (2 : ℝ) ≤ ‖p.leadingCoeff‖ := by
          have hlc : p.leadingCoeff = (P₀.leadingCoeff : ℂ) :=
            Polynomial.leadingCoeff_map_of_injective Int.cast_injective P₀
          rw [hlc, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs]
          exact_mod_cast hcd_2
        exact hcd_norm.trans hle
    exact intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_two_le_mahlerMeasure hp_ne h2_le_M
  -- Now `|P₀.coeff 0| = 1` and `|P₀.leadingCoeff| = 1`.
  push Not at hend2
  have hc0 : |P₀.coeff 0| = 1 := by
    have h1 : 1 ≤ |P₀.coeff 0| := Int.one_le_abs hconst_ne
    omega
  have hcd : |P₀.leadingCoeff| = 1 := by
    have h1 : 1 ≤ |P₀.leadingCoeff| := Int.one_le_abs hlead_ne
    omega
  -- Branch 2: Binomial `∀ j, 1 ≤ j → j < P₀.natDegree → P₀.coeff j = 0`.
  by_cases hbin : ∀ j : ℕ, 1 ≤ j → j < P₀.natDegree → P₀.coeff j = 0
  · left
    exact intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_binomial hd1 hc0 hcd hbin
  -- Non-binomial: extract two-sided edge gap `1 ≤ k`, `2 * k ≤ P₀.natDegree`.
  push Not at hbin
  obtain ⟨j₀, hj1, hjd, hjne⟩ := hbin
  obtain ⟨k, hk1, h2k_le, hne_k, hgap⟩ := exists_twoSided_edgeGap hj1 hjd hjne
  -- Branch 3: Balanced edge gap `2 * k = P₀.natDegree`.
  rcases eq_or_lt_of_le h2k_le with h2k_eq | h2k_lt
  · right
    obtain ⟨hle_bal, hiff_bal⟩ :=
      intHigherMahlerMeasure_two_of_two_mul_edgeGap_eq hconst_ne hk1 h2k_eq hgap
    refine ⟨hle_bal, ?_⟩
    constructor
    · intro heq
      obtain ⟨ε₁, ε₂, hε₁, hε₂, hP₀_eq⟩ := hiff_bal.mp heq
      exact ⟨k, ε₁, ε₂, hk1, hε₁, hε₂, hP₀_eq⟩
    · rintro ⟨k', ε₁, ε₂, hk1', hε₁, hε₂, hP₀_eq⟩
      have h0 := hgolden_eq 0 k' ε₁ ε₂ hk1' hε₁ hε₂
      simpa [hP₀_eq] using h0
  -- Unbalanced edge gap `2 * k < P₀.natDegree`.
  left
  -- Branch 4: `2 ≤ |c_0 c_k - c_d c_{d-k}|`.
  by_cases hdiff : 2 ≤ |P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)|
  · exact intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_two_le_edge_diff
      hc0 hcd hk1 h2k_lt hgap hdiff
  push Not at hdiff
  have hdiff_le1 : |P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)| ≤ 1 := by
    omega
  have hsum_ge1 : 1 ≤ |P₀.coeff 0 * P₀.coeff k + P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)| := by
    by_contra hlt1
    have hsum0 : P₀.coeff 0 * P₀.coeff k + P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) = 0 := by
      have h0 : |P₀.coeff 0 * P₀.coeff k + P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)| = 0 := by
        have hnn := abs_nonneg (P₀.coeff 0 * P₀.coeff k + P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k))
        omega
      exact abs_eq_zero.mp h0
    have hdiff_ge2 : 2 ≤ |P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)| := by
      rcases hne_k with hck | hcdk
      · have heq2 : P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) =
            2 * (P₀.coeff 0 * P₀.coeff k) := by omega
        rw [heq2, abs_mul, abs_mul, hc0, one_mul, show |(2 : ℤ)| = 2 by norm_num]
        have h1 : 1 ≤ |P₀.coeff k| := Int.one_le_abs hck
        omega
      · have heq2 : P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) =
            -(2 * (P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k))) := by omega
        rw [heq2, abs_neg, abs_mul, abs_mul, hcd, one_mul, show |(2 : ℤ)| = 2 by norm_num]
        have h1 : 1 ≤ |P₀.coeff (P₀.natDegree - k)| := Int.one_le_abs hcdk
        omega
    omega
  -- Branch 5: `M(P₀) = 1` or `φ ≤ M(P₀)`.
  have hP₀_not_mono : ¬ IsMonomialPoly P₀ := by
    rintro ⟨c, s, hs⟩
    have h0 := congr_arg (fun q : ℤ[X] ↦ q.coeff 0) hs
    have hj := congr_arg (fun q : ℤ[X] ↦ q.coeff j₀) hs
    rw [Polynomial.coeff_C_mul_X_pow] at h0 hj
    by_cases hs0 : s = 0
    · subst hs0
      have hj0_ne : j₀ ≠ 0 := by omega
      simp [hj0_ne] at hj
      exact hjne hj
    · have h0s : (0 : ℕ) ≠ s := Ne.symm hs0
      simp [h0s] at h0
      exact hconst_ne h0
  have hM_ge1 : 1 ≤ p.mahlerMeasure := by
    have h1 : (1 : ℝ) ≤ ‖p.leadingCoeff‖ := by
      have hlc : p.leadingCoeff = (P₀.leadingCoeff : ℂ) :=
        Polynomial.leadingCoeff_map_of_injective Int.cast_injective P₀
      rw [hlc, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs, hcd]
      norm_num
    exact Polynomial.one_le_mahlerMeasure_of_one_le_norm_leadingCoeff h1
  rcases eq_or_lt_of_le hM_ge1 with hM_eq1 | hM_gt1
  · exact intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_mahlerMeasure_eq_one
      hP₀_not_mono hM_eq1.symm
  · by_cases hφ_le : Real.goldenRatio ≤ p.mahlerMeasure
    · exact intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_goldenRatio_le_mahlerMeasure
        hc0 hcd hk1 h2k_lt hne_k hgap hφ_le
    · exact hsub hc0 hcd hM_gt1 (lt_of_not_ge hφ_le) hk1 h2k_lt hgap hdiff_le1 hsum_ge1

end TruthMines.HigherMahlerMeasure
