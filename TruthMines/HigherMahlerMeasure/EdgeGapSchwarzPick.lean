import Mathlib.Analysis.Complex.MeanValue
import TruthMines.HigherMahlerMeasure.UnitMahlerAndPowerSub

/-!
# Two-Function Schwarz–Pick Edge-Gap Inequality and the `2k = d` / `|a - b| ≥ 2` Reductions

This module establishes the complex-analytic Schwarz–Pick edge-gap inequality and the two-sided
edge-gap reduction toward Remark 17 of M. N. Lalín and K. Sinha (*Ramanujan J.* **26** (2011),
257–294, DOI `10.1007/s11139-010-9278-6`):

1. **Two-Function Schwarz–Pick Edge-Gap Theorem (`norm_sub_edge_coeff_le_two_mul_mahlerMeasure_sub_inv`,
   `abs_sub_edge_coeff_le_two_mul_mahlerMeasure_sub_inv`)**: for every complex polynomial `p : ℂ[X]`
   of degree `d ≥ 1` with `‖p.coeff 0‖ = 1`, `‖p.leadingCoeff‖ = 1`, `1 < p.mahlerMeasure`, and
   `1 ≤ k` such that `p.coeff i = 0` and `p.coeff (d - i) = 0` for all `1 ≤ i < k`, cancelling the
   shared outer polynomial `G = conjOuterPoly d (diskRoot ∘ polyRoots p)` in `p / (M G)` and
   `p* / (M G)` and applying the disk automorphism `φ_{M⁻¹}(w) = (w - M⁻¹) / (1 - M⁻¹ w)` together
   with Cauchy's mean value property yields
   `‖p.coeff k / p.coeff 0 - conj (p.coeff (d - k) / p.leadingCoeff)‖ ≤ 2 * (M - M⁻¹)`.
2. **Circle `L^2` Parseval identity and exact circle modulus against `conjOuterPoly`**:
   `‖p.eval z‖ = p.mahlerMeasure * ‖G.eval z‖` for all `‖z‖ = 1`, and
   `∑ j ∈ range (d + 1), ‖p.coeff j‖ ^ 2 = circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1`.
3. **Golden-envelope monotonicity and complete closing of `2k = d` and `|a - b| ≥ 2` (`2k < d`)**:
   - when `2 * k = d`, `P₀ = Q.comp (X ^ k)` reduces directly to the quadratic classification in
     `UnitMahlerAndPowerSub.lean`;
   - when `2 * k < d` and `2 ≤ |c₀ * c_k - c_d * c_{d-k}|` (covering all `N_k = 0` and all
     `|a - b| ≥ 2`), Schwarz–Pick forces `φ ≤ M`, golden-envelope coercivity forces `m_2(P₀) > c_gold`
     for `φ < M`, and at `M = φ` binomial outer rigidity forces `‖P₀‖_2^2 = φ^2 + φ⁻² = 3`,
     contradicting `∑ c_j^2 ≥ 4`.
-/

set_option autoImplicit false

namespace TruthMines.HigherMahlerMeasure

open Polynomial Real Finset MeasureTheory

/-! ## Section 1: Conjugate-reciprocal polynomials `conjReflect d p` -/

/-- The degree-`d` conjugate-reciprocal polynomial `p*(X) = X^d conj(p(1 / conj X))`, defined
algebraically as `reflect d (p.map (starRingEnd ℂ))`. -/
noncomputable def conjReflect (d : ℕ) (p : ℂ[X]) : ℂ[X] :=
  reflect d (p.map (starRingEnd ℂ))

lemma conjReflect_coeff {d m : ℕ} (p : ℂ[X]) (hm : m ≤ d) :
    (conjReflect d p).coeff m = starRingEnd ℂ (p.coeff (d - m)) := by
  dsimp [conjReflect]
  rw [coeff_reflect, revAt_le hm, Polynomial.coeff_map]

lemma reflect_reflectedRootPoly (d : ℕ) (μ : Fin d → ℂ) :
    reflect d (reflectedRootPoly d μ) = outerPoly d μ := by
  induction d with
  | zero =>
      simp [reflectedRootPoly, outerPoly]
  | succ m ih =>
      rw [reflectedRootPoly, Fin.prod_univ_castSucc, outerPoly, Fin.prod_univ_castSucc]
      have hdeg1 : (reflectedRootPoly m (fun i : Fin m ↦ μ i.castSucc)).natDegree ≤ m :=
        (reflectedRootPoly_natDegree m _).le
      have hdeg2 : (X - C (μ (Fin.last m))).natDegree ≤ 1 :=
        (Polynomial.natDegree_X_sub_C _).le
      change reflect (m + 1)
        (reflectedRootPoly m (fun i : Fin m ↦ μ i.castSucc) * (X - C (μ (Fin.last m)))) = _
      rw [reflect_mul _ _ hdeg1 hdeg2, ih (fun i ↦ μ i.castSucc)]
      congr 1
      have hlin : (X - C (μ (Fin.last m)) : ℂ[X]) =
          C (1 : ℂ) * X ^ 1 + C (-μ (Fin.last m)) * X ^ 0 := by
        simp [sub_eq_add_neg]
      rw [hlin, reflect_add, reflect_C_mul_X_pow, reflect_C_mul_X_pow,
        revAt_le (le_refl 1), revAt_le (Nat.zero_le 1)]
      simp [sub_eq_add_neg]

lemma conjReflect_C_mul_prod (d : ℕ) (a : ℂ) (α : Fin d → ℂ) :
    conjReflect d (C a * ∏ j : Fin d, (X - C (α j))) =
      C (starRingEnd ℂ a) * ∏ j : Fin d, (1 - C (starRingEnd ℂ (α j)) * X) := by
  dsimp [conjReflect]
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
  have hmap_prod : (∏ x : Fin d, Polynomial.map (starRingEnd ℂ) (X - C (α x))) =
      reflectedRootPoly d (fun j ↦ starRingEnd ℂ (α j)) := by
    dsimp [reflectedRootPoly]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp
  rw [hmap_prod, reflect_C_mul, reflect_reflectedRootPoly]
  rfl

/-! ## Section 2: Blaschke polynomial pairs on `𝔻` and Möbius disk automorphisms -/

lemma norm_one_sub_conj_mul_sq_sub_norm_sub_sq (β z : ℂ) :
    ‖1 - starRingEnd ℂ β * z‖ ^ 2 - ‖z - β‖ ^ 2 =
      (1 - ‖β‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, sub_eq_add_neg, Complex.normSq_add,
    Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_one]
  simp only [Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

private lemma blaschkePair_closedDisk {ι : Type*} (S : Finset ι) (β : ι → ℂ) {η : ℂ}
    (hη : ‖η‖ = 1) (hβ : ∀ i ∈ S, ‖β i‖ < 1) :
    let U : ℂ[X] := C η * ∏ i ∈ S, (X - C (β i))
    let D : ℂ[X] := ∏ i ∈ S, (1 - C (starRingEnd ℂ (β i)) * X)
    D.eval 0 = 1 ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → D.eval z ≠ 0 ∧ ‖U.eval z‖ ≤ ‖D.eval z‖) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖U.eval z‖ = ‖D.eval z‖) := by
  intro U D
  have hD0 : D.eval 0 = 1 := by
    dsimp [D]; simp [Polynomial.eval_prod]
  have hfac_ne : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ i ∈ S, 1 - starRingEnd ℂ (β i) * z ≠ 0 := by
    intro z hz i hi h0
    have heq : starRingEnd ℂ (β i) * z = 1 := (sub_eq_zero.mp h0).symm
    have hn : ‖starRingEnd ℂ (β i) * z‖ = 1 := by rw [heq, norm_one]
    rw [norm_mul, RingHomIsometric.norm_map] at hn
    have hlt : ‖β i‖ * ‖z‖ < 1 :=
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_lt (by rw [mul_one]; exact hβ i hi)
    linarith
  have hfac_le : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ i ∈ S,
      ‖z - β i‖ ≤ ‖1 - starRingEnd ℂ (β i) * z‖ := by
    intro z hz i hi
    have hdiff := norm_one_sub_conj_mul_sq_sub_norm_sub_sq (β i) z
    have h1 : 0 ≤ 1 - ‖β i‖ ^ 2 := by
      nlinarith [hβ i hi, norm_nonneg (β i)]
    have h2 : 0 ≤ 1 - ‖z‖ ^ 2 := by
      nlinarith [hz, norm_nonneg z]
    have hsq : ‖z - β i‖ ^ 2 ≤ ‖1 - starRingEnd ℂ (β i) * z‖ ^ 2 := by
      nlinarith [mul_nonneg h1 h2]
    nlinarith [norm_nonneg (z - β i), norm_nonneg (1 - starRingEnd ℂ (β i) * z)]
  have hfac_eq : ∀ z : ℂ, ‖z‖ = 1 → ∀ i ∈ S,
      ‖z - β i‖ = ‖1 - starRingEnd ℂ (β i) * z‖ := by
    intro z hz i _
    have hdiff := norm_one_sub_conj_mul_sq_sub_norm_sub_sq (β i) z
    rw [hz, one_pow, sub_self, mul_zero] at hdiff
    nlinarith [norm_nonneg (z - β i), norm_nonneg (1 - starRingEnd ℂ (β i) * z)]
  refine ⟨hD0, fun z hz ↦ ⟨?_, ?_⟩, fun z hz ↦ ?_⟩
  · dsimp [D]
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
      simpa [eval_sub, eval_one, eval_mul, eval_C, eval_X] using hfac_ne z hz i hi
  · dsimp [U, D]
    rw [eval_mul, eval_C, Polynomial.eval_prod, Polynomial.eval_prod,
      norm_mul, hη, one_mul, norm_prod, norm_prod]
    have haux : ∀ T : Finset ι, T ⊆ S →
        ∏ i ∈ T, ‖(X - C (β i)).eval z‖ ≤
          ∏ i ∈ T, ‖(1 - C (starRingEnd ℂ (β i)) * X).eval z‖ := by
      intro T
      induction T using Finset.cons_induction with
      | empty => intro _; simp
      | cons a T _ ih =>
          intro hTS
          rw [Finset.prod_cons, Finset.prod_cons]
          have haS : a ∈ S := hTS (Finset.mem_cons_self a T)
          have hTS' : T ⊆ S := fun x hx ↦ hTS (Finset.mem_cons_of_mem hx)
          have ha_le : ‖(X - C (β a)).eval z‖ ≤ ‖(1 - C (starRingEnd ℂ (β a)) * X).eval z‖ := by
            simpa [eval_sub, eval_one, eval_mul, eval_C, eval_X] using hfac_le z hz a haS
          exact mul_le_mul ha_le (ih hTS')
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
    exact haux S (Finset.Subset.refl S)
  · dsimp [U, D]
    rw [eval_mul, eval_C, Polynomial.eval_prod, Polynomial.eval_prod,
      norm_mul, hη, one_mul, norm_prod, norm_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simpa [eval_sub, eval_one, eval_mul, eval_C, eval_X] using hfac_eq z hz i hi

private lemma mobiusShift_blaschkePair {U D : ℂ[X]} {u₀ : ℝ}
    (hu0_pos : 0 < u₀) (hu0_lt1 : u₀ < 1)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ 1 → D.eval z ≠ 0 ∧ ‖U.eval z‖ ≤ ‖D.eval z‖)
    (hcirc : ∀ z : ℂ, ‖z‖ = 1 → ‖U.eval z‖ = ‖D.eval z‖) :
    let V : ℂ[X] := U - C (u₀ : ℂ) * D
    let W : ℂ[X] := D - C (u₀ : ℂ) * U
    (∀ z : ℂ, ‖z‖ ≤ 1 → W.eval z ≠ 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖V.eval z / W.eval z‖ = 1) := by
  intro V W
  have hW_ne : ∀ z : ℂ, ‖z‖ ≤ 1 → W.eval z ≠ 0 := by
    intro z hz h0
    obtain ⟨hD_ne, hUD⟩ := hdisk z hz
    dsimp [W] at h0
    rw [eval_sub, eval_mul, eval_C] at h0
    have heq : D.eval z = (u₀ : ℂ) * U.eval z := sub_eq_zero.mp h0
    have hn := congr_arg norm heq
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0_pos] at hn
    have hD_pos : 0 < ‖D.eval z‖ := norm_pos_iff.mpr hD_ne
    nlinarith
  refine ⟨hW_ne, fun z hz ↦ ?_⟩
  have hW_z_ne : W.eval z ≠ 0 := hW_ne z hz.le
  have hD_z_ne : D.eval z ≠ 0 := (hdisk z hz.le).1
  have hUD_eq : ‖U.eval z‖ = ‖D.eval z‖ := hcirc z hz
  set w : ℂ := U.eval z / D.eval z
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]; rw [norm_div, hUD_eq, div_self (norm_ne_zero_iff.mpr hD_z_ne)]
  have hquot : V.eval z / W.eval z = (w - (u₀ : ℂ)) / (1 - (u₀ : ℂ) * w) := by
    dsimp [V, W, w]
    simp only [eval_sub, eval_mul, eval_C]
    field_simp [hD_z_ne, hW_z_ne]
  have hid := norm_one_sub_conj_mul_sq_sub_norm_sub_sq (u₀ : ℂ) w
  rw [Complex.conj_ofReal, hw_norm, one_pow, sub_self, mul_zero] at hid
  have hnum_eq : ‖w - (u₀ : ℂ)‖ = ‖1 - (u₀ : ℂ) * w‖ := by
    nlinarith [norm_nonneg (w - (u₀ : ℂ)), norm_nonneg (1 - (u₀ : ℂ) * w)]
  have hden_ne : ‖1 - (u₀ : ℂ) * w‖ ≠ 0 := by
    intro h0
    have h1 : (u₀ : ℂ) * w = 1 := (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
    have hn := congr_arg norm h1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0_pos,
      hw_norm, mul_one, norm_one] at hn
    linarith
  rw [hquot, norm_div, hnum_eq, div_self hden_ne]

private lemma coeff_zero_lt_of_mul_coeff_zero_lt {A E : ℂ[X]} {k : ℕ}
    (hA0 : A.coeff 0 ≠ 0)
    (hzero : ∀ m : ℕ, m < k → (A * E).coeff m = 0) :
    (∀ m : ℕ, m < k → E.coeff m = 0) ∧ (A * E).coeff k = A.coeff 0 * E.coeff k := by
  have hE0 : ∀ m : ℕ, m < k → E.coeff m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro hmk
        have hmul_m := hzero m hmk
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ A.coeff i * E.coeff j) m] at hmul_m
        rw [Finset.sum_eq_single 0] at hmul_m
        · simp only [Nat.sub_zero] at hmul_m
          exact (mul_eq_zero.mp hmul_m).resolve_left hA0
        · intro i hi hi0
          have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hsub_lt : m - i < m := by omega
          rw [ih (m - i) hsub_lt (hsub_lt.trans hmk), mul_zero]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) hnot
  refine ⟨hE0, ?_⟩
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ A.coeff i * E.coeff j) k]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hi0
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub_lt : k - i < k := by omega
    rw [hE0 (k - i) hsub_lt, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) hnot

private lemma exists_eq_X_pow_mul_of_coeff_lt_zero (E : ℂ[X]) (k : ℕ)
    (hzero : ∀ m : ℕ, m < k → E.coeff m = 0) :
    ∃ R : ℂ[X], E = X ^ k * R ∧ R.eval 0 = E.coeff k := by
  let R : ℂ[X] := ∑ i ∈ Finset.range (E.natDegree + 1), C (E.coeff (i + k)) * X ^ i
  refine ⟨R, ?_, ?_⟩
  · ext m
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ i : ℕ,
        (X ^ k * (C (E.coeff (i + k)) * X ^ i)).coeff m =
          if m = i + k then E.coeff (i + k) else 0 := fun i ↦ by
      have hcomm : X ^ k * (C (E.coeff (i + k)) * X ^ i) =
          C (E.coeff (i + k)) * X ^ (i + k) := by
        rw [← mul_assoc, mul_comm (X ^ k), mul_assoc, ← pow_add, add_comm k i]
      rw [hcomm, Polynomial.coeff_C_mul_X_pow]
    simp_rw [hterm]
    by_cases hmk : m < k
    · rw [hzero m hmk, Finset.sum_eq_zero]
      intro i _; have hne : m ≠ i + k := by omega
      simp [hne]
    · by_cases hmd : m ≤ E.natDegree
      · rw [Finset.sum_eq_single (m - k)]
        · have heq : m - k + k = m := by omega
          simp [heq]
        · intro i _ hne; have hne' : m ≠ i + k := by omega
          simp [hne']
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · have hgt : E.natDegree < m := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Finset.sum_eq_zero]
        intro i _
        by_cases heq : m = i + k
        · subst heq; simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        · simp [heq]
  · rw [ ← Polynomial.coeff_zero_eq_eval_zero]
    dsimp [R]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · rw [Polynomial.coeff_C_mul_X_pow]; simp
    · intro i _ hi0; rw [Polynomial.coeff_C_mul_X_pow]; simp [hi0.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot

/-! ## Section 3: Outer-Blaschke polynomial cancellation and Two-Function Schwarz–Pick -/

private lemma mahlerMeasure_eq_prod_polyRoots_of_norm_leadingCoeff_eq_one {p : ℂ[X]}
    (hcd : ‖p.leadingCoeff‖ = 1) :
    p.mahlerMeasure = ∏ j : Fin p.natDegree, max (1 : ℝ) ‖polyRoots p j‖ := by
  have hlen : p.roots.toList.length = p.natDegree := by
    rw [Multiset.length_toList]
    exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits p)
  rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hcd, one_mul]
  rw [← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe]
  conv_lhs => rw [← List.ofFn_get p.roots.toList]
  rw [List.map_ofFn, Fin.prod_ofFn]
  exact (Finset.prod_congr rfl fun _ _ ↦ rfl).trans
    (Fin.prod_congr' (M := ℝ) (fun j : Fin p.natDegree ↦ max (1 : ℝ) ‖polyRoots p j‖) hlen)

/-- On the unit circle `‖z‖ = 1`, every nonzero complex polynomial `p` with `‖p.leadingCoeff‖ = 1`
has `‖p.eval z‖ = p.mahlerMeasure * ‖(conjOuterPoly p.natDegree (diskRoot ∘ polyRoots p)).eval z‖`. -/
theorem norm_eval_eq_mahlerMeasure_mul_conjOuterPoly {p : ℂ[X]} (hp : p ≠ 0)
    (hcd : ‖p.leadingCoeff‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖p.eval z‖ =
      p.mahlerMeasure *
        ‖(conjOuterPoly p.natDegree (fun j ↦ diskRoot (polyRoots p j))).eval z‖ := by
  set d : ℕ := p.natDegree
  let α : Fin d → ℂ := polyRoots p
  have hp_fac := eq_C_leadingCoeff_mul_prod_polyRoots hp
  have hM := mahlerMeasure_eq_prod_polyRoots_of_norm_leadingCoeff_eq_one hcd
  conv_lhs => rw [hp_fac]
  rw [eval_mul, eval_C, Polynomial.eval_prod, norm_mul, hcd, one_mul, norm_prod, hM]
  dsimp [conjOuterPoly, outerPoly]
  rw [Polynomial.eval_prod, norm_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  by_cases hle : ‖α j‖ ≤ 1
  · have hd : diskRoot (α j) = α j := by simp [diskRoot, hle]
    rw [hd, max_eq_left hle, one_mul]
    have hid := norm_one_sub_conj_mul_sq_sub_norm_sub_sq (α j) z
    rw [hz, one_pow, sub_self, mul_zero] at hid
    nlinarith [norm_nonneg (z - α j), norm_nonneg (1 - starRingEnd ℂ (α j) * z)]
  · have hgt : 1 < ‖α j‖ := lt_of_not_ge hle
    have hα_pos : 0 < ‖α j‖ := zero_lt_one.trans hgt
    have hα_ne : α j ≠ 0 := norm_pos_iff.mp hα_pos
    have hd : starRingEnd ℂ (diskRoot (α j)) = (α j)⁻¹ := by
      unfold diskRoot
      simp only [hle, ↓reduceIte, map_inv₀, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [hd, max_eq_right hgt.le]
    have hlin : z - α j = (-α j) * (1 - (α j)⁻¹ * z) := by
      field_simp [hα_ne]; ring
    rw [hlin, norm_mul, norm_neg]

/-- **Two-Function Schwarz–Pick Edge-Gap Inequality (`ℂ[X]`)**: if `p : ℂ[X]` has degree `d ≥ 1`,
`‖p.coeff 0‖ = 1`, `‖p.leadingCoeff‖ = 1`, `1 < p.mahlerMeasure`, and `1 ≤ k` with
`p.coeff i = 0` and `p.coeff (d - i) = 0` for all `1 ≤ i < k`, then
`‖p.coeff k / p.coeff 0 - starRingEnd ℂ (p.coeff (d - k) / p.leadingCoeff)‖ ≤
  2 * (p.mahlerMeasure - (p.mahlerMeasure)⁻¹)`. -/
theorem norm_sub_edge_coeff_le_two_mul_mahlerMeasure_sub_inv {p : ℂ[X]}
    (hd : 1 ≤ p.natDegree) (hc0 : ‖p.coeff 0‖ = 1) (hcd : ‖p.leadingCoeff‖ = 1)
    (hM1 : 1 < p.mahlerMeasure) {k : ℕ} (_hk1 : 1 ≤ k) (hkd : k ≤ p.natDegree)
    (hgap : ∀ i : ℕ, 1 ≤ i → i < k → p.coeff i = 0 ∧ p.coeff (p.natDegree - i) = 0) :
    ‖p.coeff k / p.coeff 0 - starRingEnd ℂ (p.coeff (p.natDegree - k) / p.leadingCoeff)‖ ≤
      2 * (p.mahlerMeasure - (p.mahlerMeasure)⁻¹) := by
  set d : ℕ := p.natDegree
  have hp_ne : p ≠ 0 := fun h0 ↦ by simp [d, h0] at hd
  set c₀ : ℂ := p.coeff 0
  set c_d : ℂ := p.leadingCoeff
  have hc0_ne : c₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hc0]; exact one_ne_zero)
  have hcd_ne : c_d ≠ 0 := norm_ne_zero_iff.mp (by rw [hcd]; exact one_ne_zero)
  set M : ℝ := p.mahlerMeasure
  have hM_pos : 0 < M := zero_lt_one.trans hM1
  set u₀ : ℝ := M⁻¹
  have hu0_pos : 0 < u₀ := inv_pos.mpr hM_pos
  have hu0_lt1 : u₀ < 1 := inv_lt_one_of_one_lt₀ hM1
  let α : Fin d → ℂ := polyRoots p
  let lam : Fin d → ℂ := fun j ↦ diskRoot (α j)
  let G : ℂ[X] := conjOuterPoly d lam
  have hp_fac : p = C c_d * ∏ j : Fin d, (X - C (α j)) :=
    eq_C_leadingCoeff_mul_prod_polyRoots hp_ne
  have hpstar_fac : conjReflect d p =
      C (starRingEnd ℂ c_d) * ∏ j : Fin d, (1 - C (starRingEnd ℂ (α j)) * X) := by
    conv_lhs => rw [hp_fac]
    exact conjReflect_C_mul_prod d c_d α
  have hM_prod : M = ∏ j : Fin d, max (1 : ℝ) ‖α j‖ :=
    mahlerMeasure_eq_prod_polyRoots_of_norm_leadingCoeff_eq_one hcd
  have hα_ne : ∀ j : Fin d, α j ≠ 0 := by
    intro j h0
    have hev0 : p.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hp_fac, eval_mul, eval_C, Polynomial.eval_prod]
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
      simp [h0]
    have : ‖c₀‖ = 0 := by dsimp [c₀]; rw [hev0, norm_zero]
    linarith
  -- Construct Blaschke pair 1 (`S₁ = {‖α j‖ < 1}`, `S₁c = {1 ≤ ‖α j‖}`)
  let S₁ : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ ‖α j‖ < 1
  let S₁c : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ ¬ ‖α j‖ < 1
  let η₁ : ℂ := c₀⁻¹ * c_d * (u₀ : ℂ) * ∏ j ∈ S₁c, (-α j)
  have hprod_S1c : ∏ j ∈ S₁c, ‖-α j‖ = M := by
    rw [hM_prod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin d ↦ ‖α j‖ < 1)]
    have h1 : ∏ j ∈ S₁, max (1 : ℝ) ‖α j‖ = 1 :=
      Finset.prod_eq_one fun j hj ↦ max_eq_left (Finset.mem_filter.mp hj).2.le
    have h2 : ∏ j ∈ S₁c, max (1 : ℝ) ‖α j‖ = ∏ j ∈ S₁c, ‖-α j‖ :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [norm_neg, max_eq_right (le_of_not_gt (Finset.mem_filter.mp hj).2)]
    rw [h1, one_mul, h2]
  have hη₁_norm : ‖η₁‖ = 1 := by
    dsimp [η₁]
    rw [norm_mul, norm_mul, norm_mul, norm_inv, hc0, inv_one, one_mul, hcd, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0_pos, norm_prod, hprod_S1c]
    exact inv_mul_cancel₀ hM_pos.ne'
  let U₁ : ℂ[X] := C η₁ * ∏ j ∈ S₁, (X - C (α j))
  let D₁ : ℂ[X] := ∏ j ∈ S₁, (1 - C (starRingEnd ℂ (α j)) * X)
  let K₁ : ℂ[X] := ∏ j ∈ S₁c, (1 - C ((α j)⁻¹) * X)
  have hG_eq1 : G = D₁ * K₁ := by
    dsimp [G, conjOuterPoly, outerPoly, D₁, K₁]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin d ↦ ‖α j‖ < 1)]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hlt : ‖α j‖ < 1 := (Finset.mem_filter.mp hj).2
      have hd_eq : lam j = α j := by dsimp [lam]; simp [diskRoot, hlt.le]
      rw [hd_eq]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hge1 : 1 ≤ ‖α j‖ := le_of_not_gt (Finset.mem_filter.mp hj).2
      by_cases hle1 : ‖α j‖ ≤ 1
      · have hnorm1 : ‖α j‖ = 1 := le_antisymm hle1 hge1
        have hd_eq : lam j = α j := by dsimp [lam]; simp [diskRoot, hle1]
        have hconj_inv : starRingEnd ℂ (α j) = (α j)⁻¹ := by
          refine (inv_eq_of_mul_eq_one_left ?_).symm
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]; norm_num
        rw [hd_eq, hconj_inv]
      · have hd_eq : starRingEnd ℂ (lam j) = (α j)⁻¹ := by
          dsimp [lam, diskRoot]
          simp only [hle1, ↓reduceIte, map_inv₀, RingHomCompTriple.comp_apply, RingHom.id_apply]
        rw [hd_eq]
  have hp_eq1 : C (c₀⁻¹) * p = C (M : ℂ) * U₁ * K₁ := by
    have hM_η₁ : (M : ℂ) * η₁ = c₀⁻¹ * c_d * ∏ j ∈ S₁c, (-α j) := by
      dsimp [η₁, u₀]
      have hMc : (M : ℂ) * ((M⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hM_pos.ne', Complex.ofReal_one]
      calc
        (M : ℂ) * (c₀⁻¹ * c_d * ((M⁻¹ : ℝ) : ℂ) * ∏ j ∈ S₁c, (-α j))
          = ((M : ℂ) * ((M⁻¹ : ℝ) : ℂ)) * (c₀⁻¹ * c_d * ∏ j ∈ S₁c, (-α j)) := by ring
        _ = c₀⁻¹ * c_d * ∏ j ∈ S₁c, (-α j) := by rw [hMc, one_mul]
    have hS1c_prod : (∏ j ∈ S₁c, C (-α j)) * K₁ = ∏ j ∈ S₁c, (X - C (α j)) := by
      dsimp [K₁]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hne := hα_ne j
      rw [mul_sub, mul_one, ← mul_assoc, ← C_mul]
      have hmul : (-α j) * (α j)⁻¹ = -1 := by field_simp [hne]
      simp only [hmul, map_neg, map_one]; ring
    dsimp [U₁]
    calc
      C (c₀⁻¹) * p
        = C (c₀⁻¹) * (C c_d * ((∏ j ∈ S₁, (X - C (α j))) * ∏ j ∈ S₁c, (X - C (α j)))) := by
            conv_lhs => rw [hp_fac]
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin d ↦ ‖α j‖ < 1)]
      _ = C (c₀⁻¹ * c_d) * (∏ j ∈ S₁, (X - C (α j))) * ((∏ j ∈ S₁c, C (-α j)) * K₁) := by
            rw [← hS1c_prod, ← mul_assoc, ← C_mul]; ring
      _ = C (c₀⁻¹ * c_d * ∏ j ∈ S₁c, (-α j)) * (∏ j ∈ S₁, (X - C (α j))) * K₁ := by
            rw [← map_prod C (fun j ↦ -α j) S₁c, map_mul C (c₀⁻¹ * c_d)]; ring
      _ = C (M : ℂ) * (C η₁ * ∏ j ∈ S₁, (X - C (α j))) * K₁ := by
            rw [← hM_η₁, map_mul]; ring
  have hK₁0 : K₁.eval 0 = 1 := by dsimp [K₁]; simp [Polynomial.eval_prod]
  have hU₁0 : U₁.eval 0 = (u₀ : ℂ) := by
    have hev := congr_arg (fun q : ℂ[X] ↦ q.eval 0) hp_eq1
    simp only [eval_mul, eval_C, hK₁0, mul_one] at hev
    rw [← Polynomial.coeff_zero_eq_eval_zero p] at hev
    change c₀⁻¹ * c₀ = (M : ℂ) * U₁.eval 0 at hev
    rw [inv_mul_cancel₀ hc0_ne] at hev
    dsimp [u₀]; rw [Complex.ofReal_inv]
    exact (inv_eq_of_mul_eq_one_right hev.symm).symm
  -- Construct Blaschke pair 2 (`S₂ = {1 < ‖α j‖}`, `S₂c = {‖α j‖ ≤ 1}`)
  let S₂ : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ ¬ ‖α j‖ ≤ 1
  let S₂c : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ ‖α j‖ ≤ 1
  let β₂ : Fin d → ℂ := fun j ↦ (starRingEnd ℂ (α j))⁻¹
  have hβ₂_lt1 : ∀ j ∈ S₂, ‖β₂ j‖ < 1 := by
    intro j hj
    have hgt : 1 < ‖α j‖ := lt_of_not_ge (Finset.mem_filter.mp hj).2
    dsimp [β₂]
    rw [norm_inv, RingHomIsometric.norm_map]
    exact inv_lt_one_of_one_lt₀ hgt
  let η₂ : ℂ := (u₀ : ℂ) * ∏ j ∈ S₂, (-starRingEnd ℂ (α j))
  have hprod_S2 : ∏ j ∈ S₂, ‖-starRingEnd ℂ (α j)‖ = M := by
    rw [hM_prod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin d ↦ ‖α j‖ ≤ 1)]
    have h1 : ∏ j ∈ S₂c, max (1 : ℝ) ‖α j‖ = 1 :=
      Finset.prod_eq_one fun j hj ↦ max_eq_left (Finset.mem_filter.mp hj).2
    have h2 : ∏ j ∈ S₂, max (1 : ℝ) ‖α j‖ = ∏ j ∈ S₂, ‖-starRingEnd ℂ (α j)‖ :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [norm_neg, RingHomIsometric.norm_map,
          max_eq_right (lt_of_not_ge (Finset.mem_filter.mp hj).2).le]
    rw [h1, one_mul, h2]
  have hη₂_norm : ‖η₂‖ = 1 := by
    dsimp [η₂]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0_pos, norm_prod, hprod_S2]
    exact inv_mul_cancel₀ hM_pos.ne'
  let U₂ : ℂ[X] := C η₂ * ∏ j ∈ S₂, (X - C (β₂ j))
  let D₂ : ℂ[X] := ∏ j ∈ S₂, (1 - C (starRingEnd ℂ (β₂ j)) * X)
  let K₂ : ℂ[X] := ∏ j ∈ S₂c, (1 - C (starRingEnd ℂ (α j)) * X)
  have hG_eq2 : G = D₂ * K₂ := by
    dsimp [G, conjOuterPoly, outerPoly, D₂, K₂]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin d ↦ ‖α j‖ ≤ 1),
      mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hnot : ¬ ‖α j‖ ≤ 1 := (Finset.mem_filter.mp hj).2
      have hd_eq : lam j = β₂ j := by dsimp [lam, β₂]; simp [diskRoot, hnot]
      rw [hd_eq]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hle1 : ‖α j‖ ≤ 1 := (Finset.mem_filter.mp hj).2
      have hd_eq : lam j = α j := by dsimp [lam]; simp [diskRoot, hle1]
      rw [hd_eq]
  have hpstar_eq2 : C ((starRingEnd ℂ c_d)⁻¹) * conjReflect d p = C (M : ℂ) * U₂ * K₂ := by
    have hM_η₂ : (M : ℂ) * η₂ = ∏ j ∈ S₂, (-starRingEnd ℂ (α j)) := by
      dsimp [η₂, u₀]
      have hMc : (M : ℂ) * ((M⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hM_pos.ne', Complex.ofReal_one]
      rw [← mul_assoc, hMc, one_mul]
    have hS2_prod : (∏ j ∈ S₂, C (-starRingEnd ℂ (α j))) * (∏ j ∈ S₂, (X - C (β₂ j))) =
        ∏ j ∈ S₂, (1 - C (starRingEnd ℂ (α j)) * X) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hne : starRingEnd ℂ (α j) ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [RingHomIsometric.norm_map]; exact norm_ne_zero_iff.mpr (hα_ne j))
      dsimp [β₂]
      rw [mul_sub, ← C_mul]
      have hmul : (-starRingEnd ℂ (α j)) * (starRingEnd ℂ (α j))⁻¹ = -1 := by field_simp [hne]
      simp only [hmul, map_neg, map_one]; ring
    have hcd_conj_ne : starRingEnd ℂ c_d ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [RingHomIsometric.norm_map, hcd]; exact one_ne_zero)
    dsimp [U₂, K₂]
    calc
      C ((starRingEnd ℂ c_d)⁻¹) * conjReflect d p
        = C ((starRingEnd ℂ c_d)⁻¹ * starRingEnd ℂ c_d) *
            ((∏ j ∈ S₂c, (1 - C (starRingEnd ℂ (α j)) * X)) *
              ∏ j ∈ S₂, (1 - C (starRingEnd ℂ (α j)) * X)) := by
            rw [hpstar_fac, ← mul_assoc, ← C_mul,
              ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin d ↦ ‖α j‖ ≤ 1)]
      _ = (∏ j ∈ S₂c, (1 - C (starRingEnd ℂ (α j)) * X)) *
            ((∏ j ∈ S₂, C (-starRingEnd ℂ (α j))) * ∏ j ∈ S₂, (X - C (β₂ j))) := by
            rw [inv_mul_cancel₀ hcd_conj_ne, map_one, one_mul, hS2_prod]
      _ = C (M : ℂ) * (C η₂ * ∏ j ∈ S₂, (X - C (β₂ j))) *
            ∏ j ∈ S₂c, (1 - C (starRingEnd ℂ (α j)) * X) := by
            rw [← map_prod C (fun j ↦ -starRingEnd ℂ (α j)) S₂, ← hM_η₂, map_mul]; ring
  have hK₂0 : K₂.eval 0 = 1 := by dsimp [K₂]; simp [Polynomial.eval_prod]
  have hcd_conj_ne : starRingEnd ℂ c_d ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [RingHomIsometric.norm_map, hcd]; exact one_ne_zero)
  have hU₂0 : U₂.eval 0 = (u₀ : ℂ) := by
    have hev := congr_arg (fun q : ℂ[X] ↦ q.eval 0) hpstar_eq2
    simp only [eval_mul, eval_C, hK₂0, mul_one] at hev
    rw [← Polynomial.coeff_zero_eq_eval_zero (conjReflect d p),
      conjReflect_coeff p (Nat.zero_le d), Nat.sub_zero] at hev
    have hpd_cd : p.coeff d = c_d := rfl
    rw [hpd_cd, inv_mul_cancel₀ hcd_conj_ne] at hev
    dsimp [u₀]; rw [Complex.ofReal_inv]
    exact (inv_eq_of_mul_eq_one_right hev.symm).symm
  -- Extract Blaschke and Möbius properties on `closedBall 0 1`
  obtain ⟨hD₁0, hdisk₁, hcirc₁⟩ := blaschkePair_closedDisk S₁ α hη₁_norm
    (fun j hj ↦ (Finset.mem_filter.mp hj).2)
  obtain ⟨hD₂0, hdisk₂, hcirc₂⟩ := blaschkePair_closedDisk S₂ β₂ hη₂_norm hβ₂_lt1
  obtain ⟨hW₁_ne, hVW₁_circ⟩ := mobiusShift_blaschkePair hu0_pos hu0_lt1 hdisk₁ hcirc₁
  obtain ⟨hW₂_ne, hVW₂_circ⟩ := mobiusShift_blaschkePair hu0_pos hu0_lt1 hdisk₂ hcirc₂
  set V₁ : ℂ[X] := U₁ - C (u₀ : ℂ) * D₁
  set W₁ : ℂ[X] := D₁ - C (u₀ : ℂ) * U₁
  set V₂ : ℂ[X] := U₂ - C (u₀ : ℂ) * D₂
  set W₂ : ℂ[X] := D₂ - C (u₀ : ℂ) * U₂
  -- Algebraic identity linking `E = U₁ * D₂ - U₂ * D₁` to `Δ * G`
  set E : ℂ[X] := U₁ * D₂ - U₂ * D₁
  set Δ : ℂ[X] := C (c₀⁻¹) * p - C ((starRingEnd ℂ c_d)⁻¹) * conjReflect d p
  set A : ℂ[X] := C (M : ℂ) * K₁ * K₂
  have hAE_eq : A * E = Δ * G := by
    dsimp [A, E, Δ]
    calc
      (C (M : ℂ) * K₁ * K₂) * (U₁ * D₂ - U₂ * D₁)
        = (C (M : ℂ) * U₁ * K₁) * (D₂ * K₂) - (C (M : ℂ) * U₂ * K₂) * (D₁ * K₁) := by ring
      _ = (C (c₀⁻¹) * p) * G - (C ((starRingEnd ℂ c_d)⁻¹) * conjReflect d p) * G := by
            rw [← hp_eq1, ← hpstar_eq2, ← hG_eq2, ← hG_eq1]
      _ = (C (c₀⁻¹) * p - C ((starRingEnd ℂ c_d)⁻¹) * conjReflect d p) * G := by ring
  have hG0 : G.coeff 0 = 1 := by
    dsimp [G, conjOuterPoly]; exact outerPoly_coeff_zero d _
  have hΔ_lt : ∀ m : ℕ, m < k → Δ.coeff m = 0 := by
    intro m hmk
    dsimp [Δ]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [conjReflect_coeff p (Nat.zero_le d), Nat.sub_zero]
      change c₀⁻¹ * c₀ - (starRingEnd ℂ c_d)⁻¹ * starRingEnd ℂ c_d = 0
      rw [inv_mul_cancel₀ hc0_ne, inv_mul_cancel₀ hcd_conj_ne, sub_self]
    · obtain ⟨hp_m, hp_dm⟩ := hgap m hm_pos hmk
      rw [conjReflect_coeff p (hmk.le.trans hkd), hp_m, hp_dm, map_zero, mul_zero, mul_zero,
        sub_self]
  have hΔG_lt : ∀ m : ℕ, m < k → (Δ * G).coeff m = 0 := by
    intro m hmk
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ Δ.coeff i * G.coeff j) m]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : i < k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans_lt hmk
    rw [hΔ_lt i hi_lt, zero_mul]
  have hΔG_k : (Δ * G).coeff k =
      p.coeff k / c₀ - starRingEnd ℂ (p.coeff (d - k) / c_d) := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ Δ.coeff i * G.coeff j) k]
    rw [Finset.sum_eq_single k]
    · simp only [Nat.sub_self, hG0, mul_one]
      dsimp [Δ]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        conjReflect_coeff p hkd, div_eq_inv_mul, map_div₀, div_eq_inv_mul]
    · intro i hi hik
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hΔ_lt i (lt_of_le_of_ne hi_le hik), zero_mul]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot
  have hA0 : A.coeff 0 = (M : ℂ) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp [A]; simp [hK₁0, hK₂0]
  have hA0_ne : A.coeff 0 ≠ 0 := by
    rw [hA0]; exact_mod_cast hM_pos.ne'
  obtain ⟨hE_lt, hAE_k⟩ := coeff_zero_lt_of_mul_coeff_zero_lt hA0_ne
    (fun m hmk ↦ by rw [hAE_eq]; exact hΔG_lt m hmk)
  rw [hAE_eq, hΔG_k, hA0] at hAE_k
  obtain ⟨R, hE_fac, hR0⟩ := exists_eq_X_pow_mul_of_coeff_lt_zero E k hE_lt
  -- Apply Cauchy's Mean Value Property to `f z = ((1 - u₀^2) * R(z)) / (W₁(z) * W₂(z))`
  let f : ℂ → ℂ := fun z ↦
    (((1 - u₀ ^ 2 : ℝ) : ℂ) * R.eval z) / (W₁.eval z * W₂.eval z)
  have hden_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, W₁.eval z * W₂.eval z ≠ 0 := by
    intro z hz
    have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    exact mul_ne_zero (hW₁_ne z hzn) (hW₂_ne z hzn)
  have hf_cont : ContinuousOn f (Metric.closedBall 0 |1|) := by
    rw [abs_one]
    exact (continuous_const.mul R.continuous).continuousOn.div
      (W₁.continuous.mul W₂.continuous).continuousOn hden_ne
  have hf_diff : ∀ z ∈ Metric.ball (0 : ℂ) |1| \ (∅ : Set ℂ), DifferentiableAt ℂ f z := by
    intro z hz
    rw [abs_one, Set.sdiff_empty] at hz
    exact ((differentiableAt_const _).mul R.differentiableAt).div
      (W₁.differentiableAt.mul W₂.differentiableAt)
      (hden_ne z (Metric.ball_subset_closedBall hz))
  have hmva : circleAverage f 0 1 = f 0 :=
    circleAverage_of_differentiable_on_off_countable Set.countable_empty hf_cont hf_diff
  have hf_sphere : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ 2 := by
    intro z hz
    have hW1z : W₁.eval z ≠ 0 := hW₁_ne z hz.le
    have hW2z : W₂.eval z ≠ 0 := hW₂_ne z hz.le
    have hpoly_num : V₁ * W₂ - V₂ * W₁ = C ((1 - u₀ ^ 2 : ℝ) : ℂ) * (X ^ k * R) := by
      rw [← hE_fac]
      dsimp [V₁, W₁, V₂, W₂, E]
      push_cast
      simp only [map_sub, map_one, map_pow]
      ring
    have hev_num := congr_arg (fun q : ℂ[X] ↦ q.eval z) hpoly_num
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at hev_num
    have hzk_f : z ^ k * f z = V₁.eval z / W₁.eval z - V₂.eval z / W₂.eval z := by
      dsimp [f]
      have hcomm : z ^ k * ((((1 - u₀ ^ 2 : ℝ) : ℂ) * R.eval z) / (W₁.eval z * W₂.eval z)) =
          (((1 - u₀ ^ 2 : ℝ) : ℂ) * (z ^ k * R.eval z)) / (W₁.eval z * W₂.eval z) := by ring
      rw [hcomm, ← hev_num]
      field_simp [hW1z, hW2z]
    have hnorm_zk : ‖z ^ k * f z‖ = ‖f z‖ := by
      rw [norm_mul, norm_pow, hz, one_pow, one_mul]
    rw [← hnorm_zk, hzk_f]
    calc
      ‖V₁.eval z / W₁.eval z - V₂.eval z / W₂.eval z‖
        ≤ ‖V₁.eval z / W₁.eval z‖ + ‖V₂.eval z / W₂.eval z‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [hVW₁_circ z hz, hVW₂_circ z hz]
      _ = 2 := by norm_num
  have hf0_norm_le : ‖f 0‖ ≤ 2 := by
    rw [← hmva, Real.circleAverage_def, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    have hint : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap 0 1 θ)‖ ≤
        2 * |2 * Real.pi - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦
        hf_sphere (circleMap 0 1 θ) (by simp)
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at hint
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    calc
      (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap 0 1 θ)‖
        ≤ (2 * Real.pi)⁻¹ * (2 * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = 2 := by field_simp [h2pi]
  have hW₁0 : W₁.eval 0 = ((1 - u₀ ^ 2 : ℝ) : ℂ) := by
    dsimp [W₁]; rw [eval_sub, eval_mul, eval_C, hD₁0, hU₁0]; push_cast; ring
  have hW₂0 : W₂.eval 0 = ((1 - u₀ ^ 2 : ℝ) : ℂ) := by
    dsimp [W₂]; rw [eval_sub, eval_mul, eval_C, hD₂0, hU₂0]; push_cast; ring
  have h1u_pos : 0 < 1 - u₀ ^ 2 := by nlinarith
  have h1u_ne : ((1 - u₀ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1u_pos.ne'
  have hMc_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  have hf0_val : (M - M⁻¹) * ‖f 0‖ =
      ‖p.coeff k / c₀ - starRingEnd ℂ (p.coeff (d - k) / c_d)‖ := by
    have hf0_eq : ((M - M⁻¹ : ℝ) : ℂ) * f 0 =
        p.coeff k / c₀ - starRingEnd ℂ (p.coeff (d - k) / c_d) := by
      dsimp [f]
      rw [hR0, hW₁0, hW₂0]
      have hMu : ((M - M⁻¹ : ℝ) : ℂ) = (M : ℂ) * ((1 - u₀ ^ 2 : ℝ) : ℂ) := by
        dsimp [u₀]; push_cast; field_simp [hMc_ne]
      have halg : ((M - M⁻¹ : ℝ) : ℂ) *
          ((((1 - u₀ ^ 2 : ℝ) : ℂ) * E.coeff k) /
            (((1 - u₀ ^ 2 : ℝ) : ℂ) * ((1 - u₀ ^ 2 : ℝ) : ℂ))) =
          (M : ℂ) * E.coeff k := by
        rw [hMu]; field_simp [h1u_ne]
      exact halg.trans hAE_k.symm
    have hn := congr_arg norm hf0_eq
    have hM_sub_pos : 0 < M - M⁻¹ := by
      have : M⁻¹ < 1 := hu0_lt1
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_sub_pos] at hn
    exact hn
  rw [← hf0_val]
  have hM_sub_pos : 0 < M - M⁻¹ := by linarith [hu0_lt1, hM1]
  nlinarith

/-- **Integer Two-Function Schwarz–Pick Edge-Gap Corollary (`ℤ[X]`)**: if `P₀ : ℤ[X]` has degree
`d ≥ 1`, `|P₀.coeff 0| = 1`, `|P₀.leadingCoeff| = 1`, `1 < M(P₀)`, and `1 ≤ k ≤ d` with
`P₀.coeff i = 0` and `P₀.coeff (d - i) = 0` for all `1 ≤ i < k`, then
`|(P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (d - k) : ℝ)| ≤ 2 * (M(P₀) - M(P₀)⁻¹)`. -/
theorem abs_sub_edge_coeff_le_two_mul_mahlerMeasure_sub_inv {P₀ : ℤ[X]}
    (hd : 1 ≤ P₀.natDegree) (hc0 : |P₀.coeff 0| = 1) (hcd : |P₀.leadingCoeff| = 1)
    (hM1 : 1 < (P₀.map (Int.castRingHom ℂ)).mahlerMeasure)
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ P₀.natDegree)
    (hgap : ∀ i : ℕ, 1 ≤ i → i < k → P₀.coeff i = 0 ∧ P₀.coeff (P₀.natDegree - i) = 0) :
    |((P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) : ℤ) : ℝ)| ≤
      2 * ((P₀.map (Int.castRingHom ℂ)).mahlerMeasure -
        ((P₀.map (Int.castRingHom ℂ)).mahlerMeasure)⁻¹) := by
  set p : ℂ[X] := P₀.map (Int.castRingHom ℂ)
  have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  have hdeg_p : p.natDegree = P₀.natDegree := Polynomial.natDegree_map_eq_of_injective hinj P₀
  have hp_c0 : ‖p.coeff 0‖ = 1 := by
    dsimp [p]; rw [Polynomial.coeff_map]
    change ‖(P₀.coeff 0 : ℂ)‖ = 1
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs, hc0]
    norm_num
  have hp_cd : ‖p.leadingCoeff‖ = 1 := by
    dsimp [p]; rw [Polynomial.leadingCoeff_map_of_injective hinj]
    change ‖(P₀.leadingCoeff : ℂ)‖ = 1
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs, hcd]
    norm_num
  have hgap_p : ∀ i : ℕ, 1 ≤ i → i < k → p.coeff i = 0 ∧ p.coeff (p.natDegree - i) = 0 := by
    intro i hi1 hik
    obtain ⟨h1, h2⟩ := hgap i hi1 hik
    dsimp [p]; rw [hdeg_p, Polynomial.coeff_map, Polynomial.coeff_map, h1, h2, map_zero]
    exact ⟨rfl, rfl⟩
  have hsp := norm_sub_edge_coeff_le_two_mul_mahlerMeasure_sub_inv
    (by rwa [hdeg_p]) hp_c0 hp_cd hM1 hk1 (by rwa [hdeg_p]) hgap_p
  have hc0_sq : (P₀.coeff 0 : ℂ) * (P₀.coeff 0 : ℂ) = 1 := by
    have : P₀.coeff 0 = 1 ∨ P₀.coeff 0 = -1 := by
      cases le_or_gt 0 (P₀.coeff 0) with
      | inl h => rw [abs_of_nonneg h] at hc0; omega
      | inr h => rw [abs_of_neg h] at hc0; omega
    rcases this with h | h <;> rw [h] <;> norm_num
  have hcd_sq : (P₀.leadingCoeff : ℂ) * (P₀.leadingCoeff : ℂ) = 1 := by
    have : P₀.leadingCoeff = 1 ∨ P₀.leadingCoeff = -1 := by
      cases le_or_gt 0 P₀.leadingCoeff with
      | inl h => rw [abs_of_nonneg h] at hcd; omega
      | inr h => rw [abs_of_neg h] at hcd; omega
    rcases this with h | h <;> rw [h] <;> norm_num
  have hlhs : ‖p.coeff k / p.coeff 0 -
      starRingEnd ℂ (p.coeff (p.natDegree - k) / p.leadingCoeff)‖ =
      |((P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) : ℤ) : ℝ)| := by
    dsimp [p]
    rw [hdeg_p, Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map,
      Polynomial.leadingCoeff_map_of_injective hinj]
    simp only [Int.coe_castRingHom]
    have hc0_inv : ((P₀.coeff 0 : ℂ))⁻¹ = (P₀.coeff 0 : ℂ) :=
      inv_eq_of_mul_eq_one_right hc0_sq
    have hcd_inv : ((P₀.leadingCoeff : ℂ))⁻¹ = (P₀.leadingCoeff : ℂ) :=
      inv_eq_of_mul_eq_one_right hcd_sq
    rw [div_eq_inv_mul, div_eq_inv_mul, hc0_inv, hcd_inv, map_mul,
      map_intCast (starRingEnd ℂ), map_intCast (starRingEnd ℂ)]
    have hcast : (P₀.coeff 0 : ℂ) * (P₀.coeff k : ℂ) -
        (P₀.leadingCoeff : ℂ) * (P₀.coeff (P₀.natDegree - k) : ℂ) =
        (((P₀.coeff 0 * P₀.coeff k -
          P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) : ℤ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  rwa [hlhs] at hsp

/-! ## Section 4: Circle `L^2` Parseval norm, golden-envelope coercivity, and edge-gap reductions -/

theorem circleAverage_norm_eval_sq_eq_sum_norm_coeff_sq {N : ℕ} {q : ℂ[X]}
    (hdeg : q.natDegree ≤ N) :
    circleAverage (fun z ↦ ‖q.eval z‖ ^ 2) 0 1 =
      ∑ j ∈ Finset.range (N + 1), ‖q.coeff j‖ ^ 2 := by
  have heval_range : ∀ z : ℂ,
      q.eval z = ∑ j ∈ Finset.range (N + 1), q.coeff j * z ^ j := by
    intro z
    conv_lhs => rw [q.as_sum_support_C_mul_X_pow]
    rw [Polynomial.eval_finsetSum]
    have hsub : q.support ⊆ Finset.range (N + 1) := by
      intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp j hj).trans hdeg))
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    · intro j _ hj_not
      have h0 : q.coeff j = 0 := Polynomial.notMem_support_iff.mp hj_not
      simp [h0]
  suffices hcomplex : (((circleAverage (fun z ↦ ‖q.eval z‖ ^ 2) 0 1 : ℝ) : ℂ)) =
      (((∑ j ∈ Finset.range (N + 1), ‖q.coeff j‖ ^ 2 : ℝ) : ℂ)) from
    Complex.ofReal_injective hcomplex
  rw [Real.circleAverage_def, smul_eq_mul, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  have hpoint : ∀ θ : ℝ,
      (((‖q.eval (circleMap 0 1 θ)‖ ^ 2 : ℝ) : ℂ)) =
        ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          (starRingEnd ℂ (q.coeff i) * q.coeff j) *
            Complex.exp ((((j : ℤ) - (i : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
    intro θ
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm,
      heval_range (circleMap 0 1 θ), map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hz_pow : ∀ m : ℕ, (circleMap (0 : ℂ) 1 θ) ^ m =
        Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) := fun m ↦ by
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul]
      congr 1; ring
    rw [map_mul, hz_pow i, hz_pow j, ← Complex.exp_conj]
    have hconj_arg : starRingEnd ℂ ((i : ℂ) * (θ : ℂ) * Complex.I) =
        -((i : ℂ) * (θ : ℂ) * Complex.I) := by
      simp
    rw [hconj_arg]
    calc
      (starRingEnd ℂ (q.coeff i) * Complex.exp (-((i : ℂ) * (θ : ℂ) * Complex.I))) *
          (q.coeff j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I))
        = (starRingEnd ℂ (q.coeff i) * q.coeff j) *
            (Complex.exp (-((i : ℂ) * (θ : ℂ) * Complex.I)) *
              Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I)) := by ring
      _ = (starRingEnd ℂ (q.coeff i) * q.coeff j) *
            Complex.exp ((((j : ℤ) - (i : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]
            congr 2; push_cast; ring
  have hint_congr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (((‖q.eval (circleMap 0 1 θ)‖ ^ 2 : ℝ) : ℂ))) =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        (starRingEnd ℂ (q.coeff i) * q.coeff j) *
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp ((((j : ℤ) - (i : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
    simp_rw [hpoint]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact intervalIntegral.integral_const_mul _ _
      · intro j _; exact (by fun_prop : Continuous _).intervalIntegrable _ _
    · intro i _; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [hint_congr]
  simp_rw [integral_exp_int_mul_I]
  have hdiag : (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      (starRingEnd ℂ (q.coeff i) * q.coeff j) *
        (if ((j : ℤ) - (i : ℤ)) = 0 then 2 * (Real.pi : ℂ) else 0)) =
      (2 * (Real.pi : ℂ)) * (((∑ i ∈ Finset.range (N + 1), ‖q.coeff i‖ ^ 2 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [sub_self, ↓reduceIte]
      rw [mul_comm (starRingEnd ℂ (q.coeff i)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      ring
    · intro j _ hji
      have hne : ((j : ℤ) - (i : ℤ)) ≠ 0 := by omega
      simp [hne]
    · intro hnot; exact absurd hi hnot
  rw [hdiag]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- **Golden-envelope quadratic monotonicity**: for every `m ≥ log φ`,
`mahlerDilogEnvelope (log φ) + (m - log φ)^2 ≤ mahlerDilogEnvelope m`. -/
theorem mahlerDilogEnvelope_golden_add_sq_le {m : ℝ}
    (hm : Real.log Real.goldenRatio ≤ m) :
    mahlerDilogEnvelope (Real.log Real.goldenRatio) +
        (m - Real.log Real.goldenRatio) ^ 2 ≤
      mahlerDilogEnvelope m := by
  set mφ : ℝ := Real.log Real.goldenRatio
  have hmφ_pos : 0 < mφ := Real.log_pos Real.one_lt_goldenRatio
  have hm_nonneg : 0 ≤ m := hmφ_pos.le.trans hm
  set wφ : ℝ := Real.goldenRatio⁻¹ ^ 4
  have hwφ_pos : 0 < wφ := by dsimp [wφ]; positivity
  have hwφ_lt1 : wφ < 1 := by
    dsimp [wφ]
    exact pow_lt_one₀ (inv_nonneg.mpr Real.goldenRatio_pos.le)
      (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio) (by omega)
  have hexp_mφ : Real.exp (-4 * mφ) = wφ := by
    dsimp [mφ, wφ]
    have h1 : -4 * Real.log Real.goldenRatio = (4 : ℕ) * (-Real.log Real.goldenRatio) := by
      push_cast; ring
    rw [h1, Real.exp_nat_mul, Real.exp_neg, Real.exp_log Real.goldenRatio_pos]
  have hexp_m_le1 : Real.exp (-4 * m) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsum_m : Summable (fun n : ℕ ↦ (Real.exp (-4 * m)) ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) :=
    summable_realDilog_term (by rw [abs_of_pos (Real.exp_pos _)]; exact hexp_m_le1)
  have hsum_φ : Summable (fun n : ℕ ↦ wφ ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) :=
    summable_realDilog_term (by rw [abs_of_pos hwφ_pos]; exact hwφ_lt1.le)
  have hhasSum_log : HasSum (fun n : ℕ ↦ wφ ^ (n + 1) / (n + 1 : ℝ)) (-Real.log (1 - wφ)) := by
    have habs : |wφ| < 1 := by rwa [abs_of_pos hwφ_pos]
    exact Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hsum_log : Summable (fun n : ℕ ↦ wφ ^ (n + 1) / (n + 1 : ℝ)) := hhasSum_log.summable
  have hterm : ∀ n : ℕ,
      wφ ^ (n + 1) / ((n + 1 : ℝ) ^ 2) -
        4 * (m - mφ) * (wφ ^ (n + 1) / (n + 1 : ℝ)) ≤
      (Real.exp (-4 * m)) ^ (n + 1) / ((n + 1 : ℝ) ^ 2) := by
    intro n
    have hlin : 1 - 4 * (n + 1 : ℝ) * (m - mφ) ≤ Real.exp (-4 * (n + 1 : ℝ) * (m - mφ)) := by
      linarith [Real.add_one_le_exp (-4 * (n + 1 : ℝ) * (m - mφ))]
    have hprod_eq : wφ ^ (n + 1) * Real.exp (-4 * (n + 1 : ℝ) * (m - mφ)) =
        (Real.exp (-4 * m)) ^ (n + 1) := by
      rw [← hexp_mφ, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    have hmul : wφ ^ (n + 1) * (1 - 4 * (n + 1 : ℝ) * (m - mφ)) ≤
        (Real.exp (-4 * m)) ^ (n + 1) := by
      rw [← hprod_eq]
      exact mul_le_mul_of_nonneg_left hlin (pow_nonneg hwφ_pos.le _)
    have hden : (0 : ℝ) < (n + 1 : ℝ) ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right hmul hden.le
    have hne : (n + 1 : ℝ) ≠ 0 := by positivity
    calc
      wφ ^ (n + 1) / ((n + 1 : ℝ) ^ 2) - 4 * (m - mφ) * (wφ ^ (n + 1) / (n + 1 : ℝ))
        = wφ ^ (n + 1) * (1 - 4 * (n + 1 : ℝ) * (m - mφ)) / ((n + 1 : ℝ) ^ 2) := by
            field_simp [hne]
      _ ≤ (Real.exp (-4 * m)) ^ (n + 1) / ((n + 1 : ℝ) ^ 2) := hdiv
  have hsub_sum := hsum_φ.sub (hsum_log.mul_left (4 * (m - mφ)))
  have htsum_le := hsub_sum.tsum_le_tsum hterm hsum_m
  rw [hsum_φ.tsum_sub (hsum_log.mul_left (4 * (m - mφ))), tsum_mul_left,
    hhasSum_log.tsum_eq] at htsum_le
  change realDilog wφ - 4 * (m - mφ) * (-Real.log (1 - wφ)) ≤
    realDilog (Real.exp (-4 * m)) at htsum_le
  have hslope_pos : 0 < mφ + Real.log (1 - wφ) := by
    have h1w_pos : 0 < 1 - wφ := by linarith
    rw [← Real.log_mul Real.goldenRatio_pos.ne' h1w_pos.ne']
    refine Real.log_pos ?_
    -- `φ * (1 - φ⁻⁴) = 1 + φ⁻² > 1`
    have hφ_ne : Real.goldenRatio ≠ 0 := Real.goldenRatio_pos.ne'
    have hφ_id : Real.goldenRatio * (1 - wφ) = 1 + Real.goldenRatio⁻¹ ^ 2 := by
      dsimp [wφ]
      set x : ℝ := Real.goldenRatio⁻¹
      have hinv : Real.goldenRatio * x = 1 := mul_inv_cancel₀ hφ_ne
      have hφx : Real.goldenRatio = 1 + x := by nlinarith [Real.goldenRatio_sq, hinv]
      have hx2 : x ^ 2 = 1 - x := by nlinarith [hinv, hφx]
      have hx3 : x ^ 3 = 2 * x - 1 := by nlinarith [hx2]
      have hx4 : x ^ 4 = 2 - 3 * x := by nlinarith [hx2, hx3]
      nlinarith [hφx, hx2, hx4]
    rw [hφ_id]
    have : 0 < Real.goldenRatio⁻¹ ^ 2 := by positivity
    linarith
  have hnonneg_lin : 0 ≤ 2 * (m - mφ) * (mφ + Real.log (1 - wφ)) :=
    mul_nonneg (by linarith) hslope_pos.le
  rw [mahlerDilogEnvelope, mahlerDilogEnvelope]
  change mφ ^ 2 + (1 / 2) * realDilog (Real.exp (-4 * mφ)) + (m - mφ) ^ 2 ≤
    m ^ 2 + (1 / 2) * realDilog (Real.exp (-4 * m))
  rw [hexp_mφ]
  linarith

/-- Every integer binomial `P₀ : ℤ[X]` (`1 ≤ P₀.natDegree`, `|P₀.coeff 0| = 1`,
`|P₀.leadingCoeff| = 1`, and `P₀.coeff j = 0` for all `1 ≤ j < P₀.natDegree`) has complex Mahler
measure `1`, and therefore satisfies `m_2(X^2 - X - 1) < m_2(P₀)`. -/
theorem intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_binomial {P₀ : ℤ[X]}
    (hd : 1 ≤ P₀.natDegree) (hc0 : |P₀.coeff 0| = 1) (hcd : |P₀.leadingCoeff| = 1)
    (hbin : ∀ j : ℕ, 1 ≤ j → j < P₀.natDegree → P₀.coeff j = 0) :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) < intHigherMahlerMeasure 2 P₀ := by
  set d : ℕ := P₀.natDegree
  have hnot_mono : ¬ IsMonomialPoly P₀ := by
    rintro ⟨c, r, h⟩
    have h0 := congr_arg (fun q : ℤ[X] ↦ q.coeff 0) h
    have hd_c := congr_arg (fun q : ℤ[X] ↦ q.coeff d) h
    rw [Polynomial.coeff_C_mul_X_pow] at h0 hd_c
    by_cases hr0 : r = 0
    · subst hr0
      have hne : d ≠ 0 := by omega
      simp [hne] at hd_c
      change P₀.leadingCoeff = 0 at hd_c
      rw [hd_c] at hcd; norm_num at hcd
    · have hne : (0 : ℕ) ≠ r := Ne.symm hr0
      simp [hne] at h0
      rw [h0] at hc0; norm_num at hc0
  refine intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_mahlerMeasure_eq_one hnot_mono ?_
  set p : ℂ[X] := P₀.map (Int.castRingHom ℂ)
  have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  have hdeg_p : p.natDegree = d := Polynomial.natDegree_map_eq_of_injective hinj P₀
  have hp_c0 : ‖p.coeff 0‖ = 1 := by
    dsimp [p]; rw [Polynomial.coeff_map]
    change ‖(P₀.coeff 0 : ℂ)‖ = 1
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs, hc0]
    norm_num
  have hp_cd : ‖p.leadingCoeff‖ = 1 := by
    dsimp [p]; rw [Polynomial.leadingCoeff_map_of_injective hinj]
    change ‖(P₀.leadingCoeff : ℂ)‖ = 1
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs, hcd]
    norm_num
  have hp_eq_bin : p = C p.leadingCoeff * X ^ d + C (p.coeff 0) := by
    ext m
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
    by_cases hm0 : m = 0
    · subst hm0
      have h0d : (0 : ℕ) ≠ d := by omega
      simp [h0d]
    · by_cases hmd : m = d
      · rw [hmd]
        have h0d : d ≠ 0 := by omega
        simp only [ite_true, h0d, ite_false, add_zero]
        rw [← hdeg_p, Polynomial.coeff_natDegree]
      · by_cases hlt : m < d
        · have hm1 : 1 ≤ m := by omega
          have hp_m : p.coeff m = 0 := by
            dsimp [p]; rw [Polynomial.coeff_map, hbin m hm1 hlt, map_zero]
          simp [hp_m, hm0, hmd]
        · have hgt : p.natDegree < m := by omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, hm0, hmd]
  have hp_ne : p ≠ 0 := fun h0 ↦ by simp [h0] at hdeg_p; omega
  rw [mahlerMeasure_eq_prod_polyRoots_of_norm_leadingCoeff_eq_one hp_cd]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  let r_j : ℂ := polyRoots p j
  have hroot_ev : p.eval r_j = 0 := by
    have hfac := congr_arg (fun q : ℂ[X] ↦ q.eval r_j) (eq_C_leadingCoeff_mul_prod_polyRoots hp_ne)
    rw [eval_mul, Polynomial.eval_prod] at hfac
    rw [hfac]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
    dsimp [r_j]; simp
  have hbin_ev := congr_arg (fun q : ℂ[X] ↦ q.eval r_j) hp_eq_bin
  rw [hroot_ev] at hbin_ev
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hbin_ev
  have hpow_eq : p.leadingCoeff * r_j ^ d = -p.coeff 0 :=
    eq_neg_of_add_eq_zero_left hbin_ev.symm
  have hnorm_pow : ‖r_j‖ ^ d = 1 := by
    have hn := congr_arg norm hpow_eq
    rwa [norm_mul, hp_cd, one_mul, norm_pow, norm_neg, hp_c0] at hn
  have hnorm_eq1 : ‖r_j‖ = 1 := by
    rcases lt_trichotomy ‖r_j‖ 1 with hlt | heq | hgt
    · have : ‖r_j‖ ^ d < 1 := pow_lt_one₀ (norm_nonneg _) hlt (by omega)
      linarith
    · exact heq
    · have : 1 < ‖r_j‖ ^ d := one_lt_pow₀ hgt (by omega)
      linarith
  change max (1 : ℝ) ‖r_j‖ = 1
  rw [hnorm_eq1, max_self]

private lemma goldenRatio_sq_mul_one_add_inv_pow_four :
    Real.goldenRatio ^ 2 * (1 + (Real.goldenRatio⁻¹ ^ 2) ^ 2) = 3 := by
  set x : ℝ := Real.goldenRatio⁻¹
  have hφ_ne : Real.goldenRatio ≠ 0 := Real.goldenRatio_pos.ne'
  have hinv : Real.goldenRatio * x = 1 := mul_inv_cancel₀ hφ_ne
  have hφx : Real.goldenRatio = 1 + x := by nlinarith [Real.goldenRatio_sq, hinv]
  have hx2 : x ^ 2 = 1 - x := by nlinarith [hinv, hφx]
  have hprod1 : Real.goldenRatio ^ 2 * (x ^ 2) ^ 2 = x ^ 2 := by
    calc
      Real.goldenRatio ^ 2 * (x ^ 2) ^ 2 = (Real.goldenRatio * x) ^ 2 * x ^ 2 := by ring
      _ = x ^ 2 := by rw [hinv]; ring
  calc
    Real.goldenRatio ^ 2 * (1 + (x ^ 2) ^ 2)
      = Real.goldenRatio ^ 2 + Real.goldenRatio ^ 2 * (x ^ 2) ^ 2 := by ring
    _ = (1 + x) ^ 2 + x ^ 2 := by rw [hprod1, hφx]
    _ = 1 + 2 * x + (1 - x) + (1 - x) := by
        have h1 : (1 + x) ^ 2 = 1 + 2 * x + x ^ 2 := by ring
        rw [h1, hx2]
    _ = 3 := by ring

/-- **Complete closing of `|a - b| ≥ 2` for `2 * k < d`** (covering `N_k = 0` and all `|a - b| ≥ 2`):
if `P₀ : ℤ[X]` has `|P₀.coeff 0| = 1`, `|P₀.leadingCoeff| = 1`, `1 ≤ k`, `2 * k < P₀.natDegree`,
`P₀.coeff i = 0 ∧ P₀.coeff (d - i) = 0` for `1 ≤ i < k`, and
`2 ≤ |P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (d - k)|`, then
`m_2(X^2 - X - 1) < m_2(P₀)`. -/
theorem intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_two_le_edge_diff {P₀ : ℤ[X]}
    (hc0 : |P₀.coeff 0| = 1) (hcd : |P₀.leadingCoeff| = 1)
    {k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k < P₀.natDegree)
    (hgap : ∀ i : ℕ, 1 ≤ i → i < k → P₀.coeff i = 0 ∧ P₀.coeff (P₀.natDegree - i) = 0)
    (hdiff2 : 2 ≤ |P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)|) :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) < intHigherMahlerMeasure 2 P₀ := by
  set d : ℕ := P₀.natDegree
  have hd1 : 1 ≤ d := by omega
  have hkd : k ≤ d := by omega
  have hnot_mono : ¬ IsMonomialPoly P₀ := by
    rintro ⟨c, r, h⟩
    have h0 := congr_arg (fun q : ℤ[X] ↦ q.coeff 0) h
    have hd_c := congr_arg (fun q : ℤ[X] ↦ q.coeff d) h
    rw [Polynomial.coeff_C_mul_X_pow] at h0 hd_c
    by_cases hr0 : r = 0
    · subst hr0; have hne : d ≠ 0 := by omega
      simp [hne] at hd_c; change P₀.leadingCoeff = 0 at hd_c; rw [hd_c] at hcd; norm_num at hcd
    · have hne : (0 : ℕ) ≠ r := Ne.symm hr0
      simp [hne] at h0; rw [h0] at hc0; norm_num at hc0
  set p : ℂ[X] := P₀.map (Int.castRingHom ℂ)
  have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  have hdeg_p : p.natDegree = d := Polynomial.natDegree_map_eq_of_injective hinj P₀
  have hp_c0 : ‖p.coeff 0‖ = 1 := by
    dsimp [p]; rw [Polynomial.coeff_map]
    change ‖(P₀.coeff 0 : ℂ)‖ = 1
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs, hc0]
    norm_num
  have hp_cd : ‖p.leadingCoeff‖ = 1 := by
    dsimp [p]; rw [Polynomial.leadingCoeff_map_of_injective hinj]
    change ‖(P₀.leadingCoeff : ℂ)‖ = 1
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs, hcd]
    norm_num
  have hp_ne : p ≠ 0 := fun h0 ↦ by simp [h0] at hdeg_p; omega
  have hM_ge1 : 1 ≤ p.mahlerMeasure :=
    Polynomial.one_le_mahlerMeasure_of_one_le_norm_leadingCoeff hp_cd.symm.le
  rcases eq_or_lt_of_le hM_ge1 with hM_eq1 | hM_gt1
  · exact intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_mahlerMeasure_eq_one
      hnot_mono hM_eq1.symm
  -- Now `1 < M`: Schwarz–Pick gives `2 ≤ 2 * (M - M⁻¹)`, hence `φ ≤ M`.
  have hsp := abs_sub_edge_coeff_le_two_mul_mahlerMeasure_sub_inv hd1 hc0 hcd hM_gt1 hk1 hkd hgap
  have hdiff_r : (2 : ℝ) ≤
      |((P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (d - k) : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast hdiff2
  set M : ℝ := p.mahlerMeasure
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt1
  have hM_sub_ge1 : 1 ≤ M - M⁻¹ := by linarith
  have hM_sq : 0 ≤ M ^ 2 - M - 1 := by
    have hmul := mul_le_mul_of_nonneg_left hM_sub_ge1 hM_pos.le
    have hrw : M * (M - M⁻¹) = M ^ 2 - 1 := by field_simp [hM_pos.ne']
    linarith
  have hφ_le_M : Real.goldenRatio ≤ M := by
    have hφ_sq : Real.goldenRatio ^ 2 - Real.goldenRatio - 1 = 0 := by
      linarith [Real.goldenRatio_sq]
    have hfac : M ^ 2 - M - 1 - (Real.goldenRatio ^ 2 - Real.goldenRatio - 1) =
        (M - Real.goldenRatio) * (M + Real.goldenRatio - 1) := by ring
    have hsum_pos : 0 < M + Real.goldenRatio - 1 := by
      linarith [Real.one_lt_goldenRatio, hM_gt1]
    nlinarith
  have hlogφ_le : Real.log Real.goldenRatio ≤ p.logMahlerMeasure := by
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
    exact Real.log_le_log Real.goldenRatio_pos hφ_le_M
  -- Outer dilog lower bound on `p`
  let lam : Fin p.natDegree → ℂ := fun j ↦ diskRoot (polyRoots p j)
  have hlam_le1 : ∀ j : Fin p.natDegree, ‖lam j‖ ≤ 1 := fun j ↦ norm_diskRoot_le_one _
  set ρ : ℝ := ∏ j : Fin p.natDegree, ‖lam j‖
  have hprod_id : ρ * M ^ 2 = 1 := by
    have h := prod_norm_diskRoot_polyRoots_mul_mahlerMeasure_sq hp_ne
    rwa [hp_cd, hp_c0, one_mul] at h
  have hρ_eq : ρ = M⁻¹ ^ 2 := by
    have hM2_ne : M ^ 2 ≠ 0 := pow_ne_zero 2 hM_pos.ne'
    calc
      ρ = 1 / M ^ 2 := eq_div_of_mul_eq hM2_ne hprod_id
      _ = M⁻¹ ^ 2 := by rw [one_div, inv_pow]
  have hexp_eq_ρ2 : Real.exp (-4 * p.logMahlerMeasure) = ρ ^ 2 := by
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, hρ_eq]
    have h1 : -4 * Real.log M = (4 : ℕ) * (-Real.log M) := by push_cast; ring
    rw [h1, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hM_pos]
    ring
  have hdeg_p1 : 1 ≤ p.natDegree := by omega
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
  rcases lt_or_eq_of_le hφ_le_M with hφ_lt_M | hM_eq_φ
  · -- Strict `φ < M`: `mahlerDilogEnvelope` is strictly greater than `c_gold`.
    have hlog_lt : Real.log Real.goldenRatio < p.logMahlerMeasure := by
      rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
      exact Real.log_lt_log Real.goldenRatio_pos hφ_lt_M
    have hsq_pos : 0 < (p.logMahlerMeasure - Real.log Real.goldenRatio) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr hlog_lt)
    rw [hgold_env, hvar]
    linarith
  · -- `M = φ`: if `outerPowerSumEnergy = realDilog (ρ^2)`, binomial collapse contradicts `‖p‖_2^2 ≥ 4`.
    rcases lt_or_eq_of_le houter_ge with houter_lt | houter_eq
    · rw [hgold_env, hvar]
      linarith [sq_nonneg (p.logMahlerMeasure - Real.log Real.goldenRatio)]
    · exfalso
      have hρ_pos : 0 < ρ := by rw [hρ_eq]; positivity
      have hρ_lt1 : ρ < 1 := by
        rw [hρ_eq]
        exact pow_lt_one₀ (inv_nonneg.mpr hM_pos.le) (inv_lt_one_of_one_lt₀ hM_gt1) (by omega)
      have hmem : lam ∈ outerDomain p.natDegree ρ := ⟨hlam_le1, rfl⟩
      have hmin : ∀ μ ∈ outerDomain p.natDegree ρ,
          outerPowerSumEnergy p.natDegree lam ≤ outerPowerSumEnergy p.natDegree μ := by
        intro μ hμ
        rw [← houter_eq, ← hμ.2]
        exact outerPowerSumEnergy_ge_realDilog hdeg_p1 hμ.1
      obtain ⟨_, hbinom⟩ := minimizer_outerPoly_eq_binomial hdeg_p1 hρ_pos hρ_lt1 hmem hmin
      -- Compute `circleAverage (‖p.eval ·‖^2) 0 1 = M^2 * (1 + ρ^2) = φ^2 + φ⁻² = 3`.
      let G : ℂ[X] := conjOuterPoly p.natDegree lam
      have hG_binom : G = 1 + C (starRingEnd ℂ ((outerPoly p.natDegree lam).coeff p.natDegree)) *
          X ^ p.natDegree := by
        have hmap : G = (outerPoly p.natDegree lam).map (starRingEnd ℂ) := by
          simp [G, conjOuterPoly, outerPoly, Polynomial.map_prod]
        conv_lhs => rw [hmap, hbinom]
        simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      have hG_deg : G.natDegree ≤ d := by
        rw [← hdeg_p]; dsimp [G, conjOuterPoly]; exact natDegree_outerPoly_le _ _
      have hG_l2 : circleAverage (fun z ↦ ‖G.eval z‖ ^ 2) 0 1 = 1 + ρ ^ 2 := by
        rw [circleAverage_norm_eval_sq_eq_sum_norm_coeff_sq hG_deg]
        have h0_lt : 0 < d + 1 := by omega
        have hd_lt : d < d + 1 := by omega
        have hpair : ({0, d} : Finset ℕ) ⊆ Finset.range (d + 1) := by
          intro m hm
          rcases Finset.mem_insert.mp hm with rfl | hm'
          · exact Finset.mem_range.mpr h0_lt
          · rcases Finset.mem_singleton.mp hm' with rfl
            exact Finset.mem_range.mpr hd_lt
        rw [← Finset.sum_subset hpair]
        · rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ d)]
          have hc0_G : G.coeff 0 = 1 := outerPoly_coeff_zero _ _
          have hcd_G : ‖G.coeff d‖ = ρ := by
            rw [← hdeg_p]; dsimp [G]
            rw [conjOuterPoly_coeff, RingHomIsometric.norm_map, norm_outerPoly_coeff_d]
          rw [hc0_G, hcd_G, norm_one, one_pow]
        · intro m _ hm_not
          have hm0 : m ≠ 0 := fun h ↦ hm_not (by simp [h])
          have hmd : m ≠ d := fun h ↦ hm_not (by simp [h])
          have hGm : G.coeff m = 0 := by
            rw [hG_binom, Polynomial.coeff_add, Polynomial.coeff_one,
              Polynomial.coeff_C_mul_X_pow]
            have hm_ne_pdeg : m ≠ p.natDegree := by rwa [hdeg_p]
            simp [hm0, hm_ne_pdeg]
          simp [hGm]
      have hp_l2_eq3 : ∑ j ∈ Finset.range (d + 1), ‖p.coeff j‖ ^ 2 = 3 := by
        rw [← circleAverage_norm_eval_sq_eq_sum_norm_coeff_sq hdeg_p.le]
        have havg_eq : circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 =
            M ^ 2 * circleAverage (fun z ↦ ‖G.eval z‖ ^ 2) 0 1 := by
          rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul,
            mul_left_comm (M ^ 2), ← intervalIntegral.integral_const_mul (M ^ 2)
              (fun x ↦ ‖G.eval (circleMap 0 1 x)‖ ^ 2)]
          congr 1
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          have hnorm := norm_eval_eq_mahlerMeasure_mul_conjOuterPoly hp_ne hp_cd
            (z := circleMap 0 1 θ) (by simp)
          change ‖p.eval (circleMap 0 1 θ)‖ ^ 2 = M ^ 2 * ‖G.eval (circleMap 0 1 θ)‖ ^ 2
          rw [hnorm]; ring
        rw [havg_eq, hG_l2, hρ_eq, ← hM_eq_φ]
        exact goldenRatio_sq_mul_one_add_inv_pow_four
      -- On the other hand, `2 * k < d` and `|c₀ * c_k - c_d * c_{d-k}| ≥ 2` force `∑ ‖p.coeff j‖^2 ≥ 4`!
      have hp_l2_ge4 : (4 : ℝ) ≤ ∑ j ∈ Finset.range (d + 1), ‖p.coeff j‖ ^ 2 := by
        let T : Finset ℕ := {0, k, d - k, d}
        have hT_sub : T ⊆ Finset.range (d + 1) := by
          intro m hm
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
        have hsum_ge : ∑ j ∈ T, ‖p.coeff j‖ ^ 2 ≤
            ∑ j ∈ Finset.range (d + 1), ‖p.coeff j‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun _ _ _ ↦ sq_nonneg _
        have h0_not : (0 : ℕ) ∉ ({k, d - k, d} : Finset ℕ) := by simp; omega
        have hk_not : k ∉ ({d - k, d} : Finset ℕ) := by simp; omega
        have hdk_not : d - k ∉ ({d} : Finset ℕ) := by simp; omega
        have hpd_norm : ‖p.coeff d‖ = 1 := by
          rw [← hdeg_p, ← Polynomial.leadingCoeff]; exact hp_cd
        have hT_eval : ∑ j ∈ T, ‖p.coeff j‖ ^ 2 =
            2 + ‖p.coeff k‖ ^ 2 + ‖p.coeff (d - k)‖ ^ 2 := by
          dsimp [T]
          rw [Finset.sum_insert h0_not, Finset.sum_insert hk_not, Finset.sum_insert hdk_not,
            Finset.sum_singleton, hp_c0, hpd_norm]
          ring
        have hnorm_int_sq : ∀ m : ℕ, ‖p.coeff m‖ ^ 2 = ((P₀.coeff m : ℝ) ^ 2) := fun m ↦ by
          dsimp [p]; rw [Polynomial.coeff_map]
          change ‖(P₀.coeff m : ℂ)‖ ^ 2 = ((P₀.coeff m : ℝ) ^ 2)
          rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hck_sum : (2 : ℝ) ≤ ‖p.coeff k‖ ^ 2 + ‖p.coeff (d - k)‖ ^ 2 := by
          rw [hnorm_int_sq k, hnorm_int_sq (d - k)]
          have hint_ge2 : (2 : ℤ) ≤ (P₀.coeff k) ^ 2 + (P₀.coeff (d - k)) ^ 2 := by
            have htri : |P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (d - k)| ≤
                |P₀.coeff k| + |P₀.coeff (d - k)| := by
              calc
                |P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (d - k)|
                  ≤ |P₀.coeff 0 * P₀.coeff k| + |P₀.leadingCoeff * P₀.coeff (d - k)| :=
                    abs_sub _ _
                _ = |P₀.coeff k| + |P₀.coeff (d - k)| := by
                    rw [abs_mul, abs_mul, hc0, hcd, one_mul, one_mul]
            have habs_sum : 2 ≤ |P₀.coeff k| + |P₀.coeff (d - k)| := hdiff2.trans htri
            have hsq1 : |P₀.coeff k| ≤ (P₀.coeff k) ^ 2 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (P₀.coeff k)]
            have hsq2 : |P₀.coeff (d - k)| ≤ (P₀.coeff (d - k)) ^ 2 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (P₀.coeff (d - k))]
            exact add_le_add hsq1 hsq2 |>.trans' habs_sum
          exact_mod_cast hint_ge2
        calc
          (4 : ℝ) = 2 + 2 := by norm_num
          _ ≤ 2 + (‖p.coeff k‖ ^ 2 + ‖p.coeff (d - k)‖ ^ 2) := add_le_add le_rfl hck_sum
          _ = 2 + ‖p.coeff k‖ ^ 2 + ‖p.coeff (d - k)‖ ^ 2 := (add_assoc _ _ _).symm
          _ = ∑ j ∈ T, ‖p.coeff j‖ ^ 2 := hT_eval.symm
          _ ≤ ∑ j ∈ Finset.range (d + 1), ‖p.coeff j‖ ^ 2 := hsum_ge
      exact absurd (hp_l2_ge4.trans_eq hp_l2_eq3) (by norm_num)

/-- **Two-sided edge-gap extraction**: every non-binomial polynomial `P₀ : ℤ[X]`
(`∃ j, 1 ≤ j ∧ j < P₀.natDegree ∧ P₀.coeff j ≠ 0`) admits a unique two-sided edge gap `k` with
`1 ≤ k`, `2 * k ≤ P₀.natDegree`, `P₀.coeff k ≠ 0 ∨ P₀.coeff (P₀.natDegree - k) ≠ 0`, and
`P₀.coeff i = 0 ∧ P₀.coeff (P₀.natDegree - i) = 0` for all `1 ≤ i < k`. -/
lemma exists_twoSided_edgeGap {P₀ : ℤ[X]} {j₀ : ℕ}
    (hj1 : 1 ≤ j₀) (hjd : j₀ < P₀.natDegree) (hjne : P₀.coeff j₀ ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ P₀.natDegree ∧
      (P₀.coeff k ≠ 0 ∨ P₀.coeff (P₀.natDegree - k) ≠ 0) ∧
      (∀ i : ℕ, 1 ≤ i → i < k → P₀.coeff i = 0 ∧ P₀.coeff (P₀.natDegree - i) = 0) := by
  set d : ℕ := P₀.natDegree
  let S : Finset ℕ := (Finset.Icc 1 (d - 1)).filter
    fun m ↦ P₀.coeff m ≠ 0 ∨ P₀.coeff (d - m) ≠ 0
  let m₀ : ℕ := min j₀ (d - j₀)
  have hm₀_mem : m₀ ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rcases le_total j₀ (d - j₀) with hle | hle
    · rw [show m₀ = j₀ from min_eq_left hle]; exact Or.inl hjne
    · rw [show m₀ = d - j₀ from min_eq_right hle]
      have hsub : d - (d - j₀) = j₀ := by omega
      rw [hsub]; exact Or.inr hjne
  let k : ℕ := S.min' ⟨m₀, hm₀_mem⟩
  have hk_mem : k ∈ S := Finset.min'_mem S ⟨m₀, hm₀_mem⟩
  have hk_le_m₀ : k ≤ m₀ := Finset.min'_le S m₀ hm₀_mem
  have hk_Icc : k ∈ Finset.Icc 1 (d - 1) := (Finset.mem_filter.mp hk_mem).1
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_Icc).1
  have h2k : 2 * k ≤ d := by
    have h1 : k ≤ j₀ := hk_le_m₀.trans (Nat.min_le_left _ _)
    have h2 : k ≤ d - j₀ := hk_le_m₀.trans (Nat.min_le_right _ _)
    omega
  refine ⟨k, hk1, h2k, (Finset.mem_filter.mp hk_mem).2, fun i hi1 hik ↦ ?_⟩
  have hi_not : i ∉ S := fun hiS ↦ by
    have := Finset.min'_le S i hiS; omega
  have hi_Icc : i ∈ Finset.Icc 1 (d - 1) := Finset.mem_Icc.mpr ⟨hi1, by omega⟩
  have hnor : ¬ (P₀.coeff i ≠ 0 ∨ P₀.coeff (d - i) ≠ 0) :=
    fun hor ↦ hi_not (Finset.mem_filter.mpr ⟨hi_Icc, hor⟩)
  exact ⟨Classical.not_not.mp (mt Or.inl hnor), Classical.not_not.mp (mt Or.inr hnor)⟩

/-- **Complete settlement of the balanced edge-gap case `2 * k = d`**: if `P₀ : ℤ[X]` has
`P₀.coeff 0 ≠ 0`, `1 ≤ k`, `2 * k = P₀.natDegree`, and `P₀.coeff i = 0 ∧ P₀.coeff (d - i) = 0`
for all `1 ≤ i < k`, then `m_2(X^2 - X - 1) ≤ m_2(P₀)`, with equality if and only if
`P₀ = C ε₁ * (X ^ (2 * k) + C ε₂ * X ^ k - 1)` for some `ε₁, ε₂ ∈ {1, -1}`. -/
theorem intHigherMahlerMeasure_two_of_two_mul_edgeGap_eq {P₀ : ℤ[X]}
    (hc0 : P₀.coeff 0 ≠ 0) {k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k = P₀.natDegree)
    (hgap : ∀ i : ℕ, 1 ≤ i → i < k → P₀.coeff i = 0 ∧ P₀.coeff (P₀.natDegree - i) = 0) :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) ≤ intHigherMahlerMeasure 2 P₀ ∧
      (intHigherMahlerMeasure 2 P₀ = intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) ↔
        ∃ ε₁ ε₂ : ℤ, (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
          P₀ = C ε₁ * (X ^ (2 * k) + C ε₂ * X ^ k - 1)) := by
  let Q : ℤ[X] := C (P₀.coeff (2 * k)) * X ^ 2 + C (P₀.coeff k) * X + C (P₀.coeff 0)
  have hQ0 : Q.coeff 0 = P₀.coeff 0 := by
    dsimp [Q]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hQ2 : Q.coeff 2 = P₀.coeff (2 * k) := by
    dsimp [Q]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hc2k_ne : P₀.coeff (2 * k) ≠ 0 := by
    rw [h2k, ← Polynomial.leadingCoeff]
    exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at h2k; omega)
  have hQ_deg : Q.natDegree = 2 := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hQ2]; exact hc2k_ne))
    dsimp [Q]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)
    · exact ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans (by omega)
  have hP₀_comp : P₀ = Q.comp (X ^ k) := by
    have hrhs : Q.comp (X ^ k) =
        C (P₀.coeff (2 * k)) * X ^ (2 * k) + C (P₀.coeff k) * X ^ k + C (P₀.coeff 0) := by
      dsimp [Q]
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.C_comp]
      rw [← pow_mul, mul_comm k 2]
    rw [hrhs]
    ext m
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : (0 : ℕ) ≠ 2 * k := by omega
      have h2 : (0 : ℕ) ≠ k := by omega
      simp [h1, h2]
    · by_cases hmk : m = k
      · subst hmk
        simp [hm0]
      · by_cases hm2k : m = 2 * k
        · subst hm2k
          simp [hm0, hmk]
        · by_cases hlt1 : m < k
          · have hm_pos : 1 ≤ m := by omega
            simp [(hgap m hm_pos hlt1).1, hm0, hmk, hm2k]
          · by_cases hlt2 : m < 2 * k
            · have hi1 : 1 ≤ 2 * k - m := by omega
              have hik : 2 * k - m < k := by omega
              have hsub := (hgap (2 * k - m) hi1 hik).2
              rw [← h2k, show 2 * k - (2 * k - m) = m by omega] at hsub
              simp [hsub, hm0, hmk, hm2k]
            · have hgt : P₀.natDegree < m := by omega
              simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, hm0, hmk, hm2k]
  have hm2_eq : intHigherMahlerMeasure 2 P₀ = intHigherMahlerMeasure 2 Q := by
    conv_lhs => rw [hP₀_comp]
    exact intHigherMahlerMeasure_comp_X_pow 2 Q hk1
  have hQ0_ne : Q.coeff 0 ≠ 0 := by rwa [hQ0]
  refine ⟨hm2_eq ▸ intHigherMahlerMeasure_two_quadratic_ge hQ_deg hQ0_ne, ?_⟩
  rw [hm2_eq, intHigherMahlerMeasure_two_quadratic_eq_iff hQ_deg hQ0_ne]
  have hcomp_quad : ∀ ε₁ ε₂ : ℤ,
      (C ε₁ * (X ^ 2 + C ε₂ * X - 1 : ℤ[X])).comp (X ^ k) =
        C ε₁ * (X ^ (2 * k) + C ε₂ * X ^ k - 1) := by
    intro ε₁ ε₂
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.add_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp]
    rw [← pow_mul, mul_comm k 2]
  constructor
  · rintro (hQ | hQ | hQ | hQ)
    · refine ⟨1, -1, Or.inl rfl, Or.inr rfl, ?_⟩
      rw [hP₀_comp, hQ, ← hcomp_quad 1 (-1)]; simp [sub_eq_add_neg]
    · refine ⟨1, 1, Or.inl rfl, Or.inl rfl, ?_⟩
      rw [hP₀_comp, hQ, ← hcomp_quad 1 1]; simp
    · refine ⟨-1, -1, Or.inr rfl, Or.inr rfl, ?_⟩
      rw [hP₀_comp, hQ, ← hcomp_quad (-1) (-1)]; simp [sub_eq_add_neg]
    · refine ⟨-1, 1, Or.inr rfl, Or.inl rfl, ?_⟩
      rw [hP₀_comp, hQ, ← hcomp_quad (-1) 1]; simp
  · rintro ⟨ε₁, ε₂, hε₁, hε₂, hP₀_eq⟩
    have hcomp_inj : Function.Injective (fun R : ℤ[X] ↦ R.comp (X ^ k : ℤ[X])) := by
      intro R₁ R₂ h
      ext n
      have hc := congr_arg (fun T : ℤ[X] ↦ T.coeff (n * k)) h
      have hcoeff_comp : ∀ R : ℤ[X], (R.comp (X ^ k)).coeff (n * k) = R.coeff n := by
        intro R
        conv_lhs => rw [R.as_sum_support_C_mul_X_pow]
        simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, mul_comm k]
        rw [Polynomial.finsetSum_coeff]
        by_cases hn_supp : n ∈ R.support
        · rw [Finset.sum_eq_single n]
          · rw [Polynomial.coeff_C_mul_X_pow]; simp
          · intro i _ hin
            rw [Polynomial.coeff_C_mul_X_pow]
            have hne : n * k ≠ i * k := fun heq ↦ hin (Nat.eq_of_mul_eq_mul_right (by omega) heq.symm)
            simp [hne]
          · intro hnot; exact absurd hn_supp hnot
        · rw [Polynomial.notMem_support_iff.mp hn_supp, Finset.sum_eq_zero]
          intro i hi
          rw [Polynomial.coeff_C_mul_X_pow]
          have hin : i ≠ n := fun h ↦ hn_supp (h ▸ hi)
          have hne : n * k ≠ i * k := fun heq ↦ hin (Nat.eq_of_mul_eq_mul_right (by omega) heq.symm)
          simp [hne]
      rwa [hcoeff_comp R₁, hcoeff_comp R₂] at hc
    have hQ_eq : Q = C ε₁ * (X ^ 2 + C ε₂ * X - 1) := by
      apply hcomp_inj
      dsimp
      rw [← hP₀_comp, hcomp_quad, hP₀_eq]
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
    · right; left; rw [hQ_eq]; simp
    · left; rw [hQ_eq]; simp [sub_eq_add_neg]
    · right; right; right; rw [hQ_eq]; simp
    · right; right; left; rw [hQ_eq]; simp [sub_eq_add_neg]

end TruthMines.HigherMahlerMeasure
