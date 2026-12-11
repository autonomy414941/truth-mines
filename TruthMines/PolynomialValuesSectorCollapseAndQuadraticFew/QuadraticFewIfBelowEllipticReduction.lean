import TruthMines.PolynomialValuesSectorCollapseAndQuadraticFew.QuadraticReciprocityAndDiscriminantObstructions

/-!
# Quadratic `FewIfBelow`: Hyperbolic Unboundedness, Parabolic `O(√N)` Resolution, and Exact Reduction to Elliptic Norm Forms

In Alpöge's `PolynomialValues.lean`, Clause (a) (`FewIfBelow`) conjectures that every bivariate
rational polynomial `f : BinaryPolynomial` whose values on `ℤ × ℤ` are bounded below satisfies
Landau's `O(N / √(log N))` value-density bound (`LandauFew f`).

Earlier `TruthMines` work (`TruthMines.RothThueAndSkolemPositivity`) resolved `FewIfBelow` only for
`f.totalDegree ≤ 1`. This module analyzes the entire quadratic frontier `f.totalDegree ≤ 2` by the
sign of the homogeneous discriminant `Δ = B² - 4 A C`:

1. **Degree-`≤ 1` Resolution** (`fewIfBelow_of_totalDegree_le_one`):
   Every polynomial of total degree `≤ 1` satisfies `FewIfBelow` (constants have `≤ 1` value;
   non-constant affine forms are unbounded below on `ℤ × ℤ`).

2. **Unconditional Hyperbolic Exclusion** (`not_bddBelow_integerEvaluation_of_pos_discriminant`):
   Every polynomial `f : BinaryPolynomial` of total degree `≤ 2` with `B² - 4 A C > 0` (whether `Δ`
   is a rational square or not) is unbounded below on `ℤ × ℤ` along an explicit rational-axis
   lattice ray.

3. **Unconditional Parabolic Resolution** (`fewIfBelow_of_parabolic_quadratic`):
   Every bounded-below polynomial `f : BinaryPolynomial` of total degree `≤ 2` with `B² - 4 A C = 0`
   collapses on `ℤ × ℤ` to an affine-square function of a single integer linear form (`#T = O(√N)`),
   hence unconditionally satisfies `LandauFew f`.

4. **Exact Equivalence with Canonical Elliptic Norm Forms**
   (`fewIfBelow_totalDegree_le_two_iff_normFormLandauFew`):
   `FewIfBelow` across all six-parameter inhomogeneous rational quadratics `f.totalDegree ≤ 2` is
   unconditionally equivalent (`↔`, without weakening) to `NormFormLandauFew`, the Landau-Bernays
   `O(N / √(log N))` bound for the canonical one-parameter positive-definite norm forms
   `u² + D v²` (`1 ≤ D`).
-/

set_option autoImplicit false

namespace TruthMines.PolynomialValuesSectorCollapseAndQuadraticFew

open scoped Classical Finset BigOperators
open Arithmetic.Deduction.BinaryValues

/-! ## Section 1: Elementary `O(√N)` / Pullback Lemmas for `LandauFew` and Degree-`≤ 1` Resolution -/

lemma sqrt_le_self_div_sqrt_log {N : ℝ} (hN : 2 ≤ N) :
    Real.sqrt N ≤ N / Real.sqrt (Real.log N) := by
  have hlog_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hsqrt_log_pos : 0 < Real.sqrt (Real.log N) := Real.sqrt_pos.mpr hlog_pos
  rw [le_div_iff₀ hsqrt_log_pos]
  have hlog_le : Real.log N ≤ N :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hsqrt_le : Real.sqrt (Real.log N) ≤ Real.sqrt N := Real.sqrt_le_sqrt hlog_le
  calc
    Real.sqrt N * Real.sqrt (Real.log N)
      ≤ Real.sqrt N * Real.sqrt N :=
        mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg N)
    _ = N := Real.mul_self_sqrt (by linarith)

/-- Any polynomial taking a constant value `c₀` on `ℤ × ℤ` satisfies `LandauFew`. -/
lemma landauFew_of_forall_eq (f : BinaryPolynomial) (c₀ : ℚ)
    (hc : ∀ z : ℤ × ℤ, integerEvaluation f z = c₀) :
    LandauFew f := by
  refine ⟨1, fun N hN T hT => ?_⟩
  have hcard_le1 : T.card ≤ 1 := by
    have hsub : T ⊆ ({c₀} : Finset ℚ) := by
      intro r hr
      obtain ⟨⟨z, rfl⟩, _⟩ := hT r hr
      rw [hc z]
      exact Finset.mem_singleton_self c₀
    exact (Finset.card_le_card hsub).trans (by simp)
  have hcard_r : (T.card : ℝ) ≤ 1 := by exact_mod_cast hcard_le1
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [one_mul]
  exact hcard_r.trans (h1_le_sqrt.trans (sqrt_le_self_div_sqrt_log hN))

/-- Pullback invariance of `LandauFew` along affine rational rescaling and lattice maps:
if `integerEvaluation f z = q_pos * integerEvaluation g (Φ z) + q_shift` (`0 < q_pos`) for all
`z : ℤ × ℤ`, then `LandauFew g → LandauFew f`. -/
lemma landauFew_of_affine_pullback {f g : BinaryPolynomial}
    {q_pos q_shift : ℚ} (hq_pos : 0 < q_pos) (Φ : ℤ × ℤ → ℤ × ℤ)
    (hpull : ∀ z : ℤ × ℤ,
      integerEvaluation f z = q_pos * integerEvaluation g (Φ z) + q_shift)
    (hg : LandauFew g) :
    LandauFew f := by
  obtain ⟨Cg, hCg⟩ := hg
  have hqr_pos : (0 : ℝ) < (q_pos : ℝ) := by exact_mod_cast hq_pos
  let K : ℝ := max 1 ((1 + |(q_shift : ℝ)|) / (q_pos : ℝ))
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  let C_pos : ℝ := max Cg 0
  have hC_pos_nn : 0 ≤ C_pos := le_max_right _ _
  refine ⟨C_pos * K, fun N hN T hT => ?_⟩
  let φ : ℚ → ℚ := fun r => (r - q_shift) / q_pos
  have hφ_inj : Function.Injective φ := by
    intro r₁ r₂ hEq
    dsimp [φ] at hEq
    have hne : q_pos ≠ 0 := hq_pos.ne'
    have := (div_eq_div_iff hne hne).mp hEq
    have hmul : (r₁ - q_shift) * q_pos = (r₂ - q_shift) * q_pos := by linarith
    have hsub := mul_right_cancel₀ hne hmul
    linarith
  let T' : Finset ℚ := T.image φ
  have hcard_eq : T'.card = T.card := Finset.card_image_of_injective T hφ_inj
  have hN'_ge2 : 2 ≤ K * N := by nlinarith
  have hT'_sub : ∀ s ∈ T', s ∈ Set.range (integerEvaluation g) ∧ |(s : ℝ)| ≤ K * N := by
    intro s hs
    obtain ⟨r, hr_mem, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨⟨z, rfl⟩, hr_abs⟩ := hT r hr_mem
    refine ⟨⟨Φ z, ?_⟩, ?_⟩
    · dsimp [φ]
      rw [hpull z]
      field_simp [hq_pos.ne']
      ring
    · dsimp [φ]
      push_cast
      rw [abs_div, abs_of_pos hqr_pos]
      have htri : |((integerEvaluation f z : ℚ) : ℝ) - (q_shift : ℝ)| ≤
          N + |(q_shift : ℝ)| := by
        calc
          |((integerEvaluation f z : ℚ) : ℝ) - (q_shift : ℝ)|
            ≤ |((integerEvaluation f z : ℚ) : ℝ)| + |(q_shift : ℝ)| := abs_sub _ _
          _ ≤ N + |(q_shift : ℝ)| := add_le_add hr_abs le_rfl
      have hnum : N + |(q_shift : ℝ)| ≤ (1 + |(q_shift : ℝ)|) * N := by
        nlinarith [abs_nonneg (q_shift : ℝ)]
      have hdiv : (N + |(q_shift : ℝ)|) / (q_pos : ℝ) ≤
          ((1 + |(q_shift : ℝ)|) / (q_pos : ℝ)) * N := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hnum hqr_pos.le
      have hK_le : ((1 + |(q_shift : ℝ)|) / (q_pos : ℝ)) * N ≤ K * N :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
      exact (div_le_div_of_nonneg_right htri hqr_pos.le).trans (hdiv.trans hK_le)
  have hbound_g := hCg (K * N) hN'_ge2 T' hT'_sub
  rw [hcard_eq] at hbound_g
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hsqrtN_pos : 0 < Real.sqrt (Real.log N) := Real.sqrt_pos.mpr hlogN_pos
  have hlog_mono : Real.log N ≤ Real.log (K * N) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hsqrt_mono : Real.sqrt (Real.log N) ≤ Real.sqrt (Real.log (K * N)) :=
    Real.sqrt_le_sqrt hlog_mono
  have hsqrtKN_pos : 0 < Real.sqrt (Real.log (K * N)) :=
    lt_of_lt_of_le hsqrtN_pos hsqrt_mono
  calc
    (T.card : ℝ) ≤ Cg * (K * N) / Real.sqrt (Real.log (K * N)) := hbound_g
    _ ≤ C_pos * (K * N) / Real.sqrt (Real.log (K * N)) := by
        apply div_le_div_of_nonneg_right _ hsqrtKN_pos.le
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    _ ≤ C_pos * (K * N) / Real.sqrt (Real.log N) :=
        div_le_div_of_nonneg_left (by positivity) hsqrtN_pos hsqrt_mono
    _ = (C_pos * K) * N / Real.sqrt (Real.log N) := by ring

/-- Every polynomial `f : BinaryPolynomial` whose integer values have the univariate square form
`integerEvaluation f z = q_pos * (L z)² + q_shift` (`0 < q_pos`, `L : ℤ × ℤ → ℤ`) satisfies
`LandauFew f` (`#T = O(√N)`). -/
lemma landauFew_of_univariate_int_sq (f : BinaryPolynomial)
    {q_pos q_shift : ℚ} (hq_pos : 0 < q_pos) (L : ℤ × ℤ → ℤ)
    (hform : ∀ z : ℤ × ℤ, integerEvaluation f z = q_pos * ((L z : ℚ) ^ 2) + q_shift) :
    LandauFew f := by
  have hqr_pos : (0 : ℝ) < (q_pos : ℝ) := by exact_mod_cast hq_pos
  let K_c : ℝ := Real.sqrt ((1 + |(q_shift : ℝ)|) / (q_pos : ℝ)) + 2
  have hK_pos : 0 < K_c := by dsimp [K_c]; positivity
  refine ⟨K_c, fun N hN T hT => ?_⟩
  obtain ⟨B_nat, hB_eq⟩ : ∃ n : ℕ,
    n = Nat.floor (Real.sqrt ((N + |(q_shift : ℝ)|) / (q_pos : ℝ))) := ⟨_, rfl⟩
  have hrad_nn : 0 ≤ (N + |(q_shift : ℝ)|) / (q_pos : ℝ) :=
    div_nonneg (by linarith [abs_nonneg (q_shift : ℝ)]) hqr_pos.le
  -- Map each r ∈ T to the unique k ∈ Fin (B_nat + 1) with r = q_pos * k^2 + q_shift
  have hrep : ∀ r ∈ T, ∃ k : ℕ, k ≤ B_nat ∧ r = q_pos * ((k : ℚ) ^ 2) + q_shift := by
    intro r hr
    obtain ⟨⟨z, rfl⟩, hr_abs⟩ := hT r hr
    let k : ℕ := (L z).natAbs
    have hk_sq : ((k : ℚ) ^ 2) = ((L z : ℚ) ^ 2) := by
      have : ((k : ℤ) ^ 2) = (L z) ^ 2 := Int.natAbs_sq (L z)
      exact_mod_cast this
    refine ⟨k, ?_, by rw [hform z, hk_sq]⟩
    have hr_val : ((integerEvaluation f z : ℚ) : ℝ) =
        (q_pos : ℝ) * (k : ℝ) ^ 2 + (q_shift : ℝ) := by
      rw [hform z, ← hk_sq]; push_cast; ring
    have hq_ksq : (q_pos : ℝ) * (k : ℝ) ^ 2 ≤ N + |(q_shift : ℝ)| := by
      have h1 : (q_pos : ℝ) * (k : ℝ) ^ 2 =
          ((integerEvaluation f z : ℚ) : ℝ) - (q_shift : ℝ) := by linarith
      have h2 := abs_sub ((integerEvaluation f z : ℚ) : ℝ) (q_shift : ℝ)
      linarith [le_abs_self (((integerEvaluation f z : ℚ) : ℝ) - (q_shift : ℝ))]
    have hksq_le : (k : ℝ) ^ 2 ≤ (N + |(q_shift : ℝ)|) / (q_pos : ℝ) :=
      (le_div_iff₀ hqr_pos).mpr (by linarith)
    have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt ((N + |(q_shift : ℝ)|) / (q_pos : ℝ)) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg k)]
      exact Real.sqrt_le_sqrt hksq_le
    rw [hB_eq]
    exact (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr hk_le_sqrt
  let ψ : ↥T → Fin (B_nat + 1) := fun r =>
    ⟨Classical.choose (hrep r.1 r.2),
      Nat.lt_succ_of_le (Classical.choose_spec (hrep r.1 r.2)).1⟩
  have hψ_inj : Function.Injective ψ := by
    intro r₁ r₂ hEq
    have hk_eq : (ψ r₁).1 = (ψ r₂).1 := congrArg Fin.val hEq
    have hv₁ := (Classical.choose_spec (hrep r₁.1 r₁.2)).2
    have hv₂ := (Classical.choose_spec (hrep r₂.1 r₂.2)).2
    exact Subtype.ext (by rw [hv₁, hv₂]; change q_pos * (((ψ r₁).1 : ℚ) ^ 2) + q_shift =
      q_pos * (((ψ r₂).1 : ℚ) ^ 2) + q_shift; rw [hk_eq])
  have hcard_le := Fintype.card_le_of_injective ψ hψ_inj
  simp only [Fintype.card_coe, Fintype.card_fin] at hcard_le
  have hcard_r : (T.card : ℝ) ≤ (B_nat : ℝ) + 1 := by exact_mod_cast hcard_le
  have hB_le : (B_nat : ℝ) ≤ Real.sqrt ((N + |(q_shift : ℝ)|) / (q_pos : ℝ)) := by
    rw [hB_eq]; exact Nat.floor_le (Real.sqrt_nonneg _)
  have hrad_le : (N + |(q_shift : ℝ)|) / (q_pos : ℝ) ≤
      ((1 + |(q_shift : ℝ)|) / (q_pos : ℝ)) * N := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hqr_pos.le
    nlinarith [abs_nonneg (q_shift : ℝ)]
  have hsqrt_prod : Real.sqrt ((N + |(q_shift : ℝ)|) / (q_pos : ℝ)) ≤
      Real.sqrt ((1 + |(q_shift : ℝ)|) / (q_pos : ℝ)) * Real.sqrt N := by
    calc
      Real.sqrt ((N + |(q_shift : ℝ)|) / (q_pos : ℝ))
        ≤ Real.sqrt (((1 + |(q_shift : ℝ)|) / (q_pos : ℝ)) * N) := Real.sqrt_le_sqrt hrad_le
      _ = Real.sqrt ((1 + |(q_shift : ℝ)|) / (q_pos : ℝ)) * Real.sqrt N :=
          Real.sqrt_mul (div_nonneg (by positivity) hqr_pos.le) N
  have h1_le_sqrtN : (1 : ℝ) ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hcard_sqrt : (T.card : ℝ) ≤ K_c * Real.sqrt N := by
    dsimp [K_c]; linarith
  calc
    (T.card : ℝ) ≤ K_c * Real.sqrt N := hcard_sqrt
    _ ≤ K_c * (N / Real.sqrt (Real.log N)) :=
        mul_le_mul_of_nonneg_left (sqrt_le_self_div_sqrt_log hN) hK_pos.le
    _ = K_c * N / Real.sqrt (Real.log N) := by ring

/-- Every polynomial `f : BinaryPolynomial` of total degree `≤ 1` satisfies `FewIfBelow`. -/
theorem fewIfBelow_of_totalDegree_le_one (f : BinaryPolynomial)
    (hdeg : f.totalDegree ≤ 1)
    (hbdd : BddBelow (Set.range (integerEvaluation f))) :
    LandauFew f := by
  have hev := (mvPoly_fin_two_deg_le_two_eval f (by omega)).2
  have hz20 : f.coeff (Finsupp.single 0 2) = 0 :=
    MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by
      change f.totalDegree < (Finsupp.single (0 : Fin 2) 2).sum (fun _ n => n)
      have hd : (Finsupp.single (0 : Fin 2) 2).sum (fun _ n => n) = 2 := by simp
      omega)
  have hz11 : f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 :=
    MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by
      change f.totalDegree < (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).sum (fun _ n => n)
      have hd : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).sum (fun _ n => n) = 2 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; simp [Fin.sum_univ_two]
      omega)
  have hz02 : f.coeff (Finsupp.single 1 2) = 0 :=
    MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by
      change f.totalDegree < (Finsupp.single (1 : Fin 2) 2).sum (fun _ n => n)
      have hd : (Finsupp.single (1 : Fin 2) 2).sum (fun _ n => n) = 2 := by simp
      omega)
  let D := f.coeff (Finsupp.single 0 1)
  let E := f.coeff (Finsupp.single 1 1)
  let F := f.coeff 0
  have hlin : ∀ z : ℤ × ℤ, integerEvaluation f z = D * (z.1 : ℚ) + E * (z.2 : ℚ) + F := by
    intro z
    unfold integerEvaluation evaluation
    rw [hev (z.1 : ℚ) (z.2 : ℚ), hz20, hz11, hz02]
    change 0 * _ + 0 * _ * _ + 0 * _ + D * _ + E * _ + F = _
    ring
  obtain ⟨B_low, hB_low⟩ := hbdd
  have hD0 : D = 0 := by
    by_contra hD_ne
    let q_target : ℚ := (B_low - F - 1) / D
    -- Pick x : ℤ along the negative D-direction so D * x ≤ B_low - F - 1
    rcases lt_or_gt_of_ne hD_ne with hD_neg | hD_pos
    · let x : ℤ := Int.ceil ((B_low - F - 1) / D) + 1
      have hx_gt : (B_low - F - 1) / D < (x : ℚ) := by
        dsimp [x]; push_cast; linarith [Int.le_ceil ((B_low - F - 1) / D)]
      have hDx : D * (x : ℚ) + F < B_low := by
        have := mul_lt_mul_of_neg_left hx_gt hD_neg
        rw [mul_div_cancel₀ _ hD_ne] at this
        linarith
      have hge : B_low ≤ integerEvaluation f (x, 0) := hB_low (Set.mem_range_self (x, 0))
      rw [hlin (x, 0)] at hge; simp only [Int.cast_zero, mul_zero, add_zero] at hge
      linarith
    · let x : ℤ := Int.floor ((B_low - F - 1) / D) - 1
      have hx_lt : (x : ℚ) < (B_low - F - 1) / D := by
        dsimp [x]; push_cast; linarith [Int.floor_le ((B_low - F - 1) / D)]
      have hDx : D * (x : ℚ) + F < B_low := by
        have := mul_lt_mul_of_pos_left hx_lt hD_pos
        rw [mul_div_cancel₀ _ hD_ne] at this
        linarith
      have hge : B_low ≤ integerEvaluation f (x, 0) := hB_low (Set.mem_range_self (x, 0))
      rw [hlin (x, 0)] at hge; simp only [Int.cast_zero, mul_zero, add_zero] at hge
      linarith
  have hE0 : E = 0 := by
    by_contra hE_ne
    rcases lt_or_gt_of_ne hE_ne with hE_neg | hE_pos
    · let y : ℤ := Int.ceil ((B_low - F - 1) / E) + 1
      have hy_gt : (B_low - F - 1) / E < (y : ℚ) := by
        dsimp [y]; push_cast; linarith [Int.le_ceil ((B_low - F - 1) / E)]
      have hEy : E * (y : ℚ) + F < B_low := by
        have := mul_lt_mul_of_neg_left hy_gt hE_neg
        rw [mul_div_cancel₀ _ hE_ne] at this
        linarith
      have hge : B_low ≤ integerEvaluation f (0, y) := hB_low (Set.mem_range_self (0, y))
      rw [hlin (0, y)] at hge; simp only [Int.cast_zero, mul_zero, zero_add] at hge
      linarith
    · let y : ℤ := Int.floor ((B_low - F - 1) / E) - 1
      have hy_lt : (y : ℚ) < (B_low - F - 1) / E := by
        dsimp [y]; push_cast; linarith [Int.floor_le ((B_low - F - 1) / E)]
      have hEy : E * (y : ℚ) + F < B_low := by
        have := mul_lt_mul_of_pos_left hy_lt hE_pos
        rw [mul_div_cancel₀ _ hE_ne] at this
        linarith
      have hge : B_low ≤ integerEvaluation f (0, y) := hB_low (Set.mem_range_self (0, y))
      rw [hlin (0, y)] at hge; simp only [Int.cast_zero, mul_zero, zero_add] at hge
      linarith
  exact landauFew_of_forall_eq f F fun z => by rw [hlin z, hD0, hE0]; ring

/-! ## Section 2: Unconditional Hyperbolic (`Δ > 0`) Unboundedness & Parabolic (`Δ = 0`) Resolution -/

/-- Any univariate quadratic sequence `k ↦ -α_pos * k² + β * k + γ` (`0 < α_pos`) over `ℚ` on `ℤ`
takes arbitrarily negative values. -/
lemma exists_int_quad_lt_of_neg_lead {α_pos β γ M : ℚ} (hα : 0 < α_pos) :
    ∃ k : ℕ, -α_pos * (k : ℚ) ^ 2 + β * (k : ℚ) + γ < M := by
  let Bnd : ℚ := (|β| + |γ - M| + 1) / α_pos + 2
  let k : ℕ := Int.toNat (Int.ceil Bnd) + 1
  have hBnd_pos : 1 < Bnd := by
    have : 0 ≤ (|β| + |γ - M| + 1) / α_pos := div_nonneg (by positivity) hα.le
    dsimp [Bnd]; linarith
  have hk_ge_Bnd : Bnd < (k : ℚ) := by
    have hceil_nn : 0 ≤ Int.ceil Bnd :=
      Int.ceil_nonneg (by linarith : (0 : ℚ) ≤ Bnd)
    have hcast : ((Int.toNat (Int.ceil Bnd) : ℕ) : ℚ) = (Int.ceil Bnd : ℚ) := by
      have : ((Int.toNat (Int.ceil Bnd) : ℕ) : ℤ) = Int.ceil Bnd := Int.toNat_of_nonneg hceil_nn
      exact_mod_cast this
    dsimp [k]; push_cast; rw [hcast]
    linarith [Int.le_ceil Bnd]
  have hk_ge1 : (1 : ℚ) ≤ (k : ℚ) := by linarith
  have hαk : |β| + |γ - M| + 1 < α_pos * (k : ℚ) := by
    have h1 : (|β| + |γ - M| + 1) / α_pos < (k : ℚ) := by dsimp [Bnd] at hk_ge_Bnd; linarith
    have := (div_lt_iff₀ hα).mp h1
    linarith
  refine ⟨k, ?_⟩
  have hβk : β * (k : ℚ) ≤ |β| * (k : ℚ) :=
    mul_le_mul_of_nonneg_right (le_abs_self β) (by linarith)
  have hγM : γ - M ≤ |γ - M| * (k : ℚ) := by
    calc
      γ - M ≤ |γ - M| := le_abs_self _
      _ = |γ - M| * 1 := (mul_one _).symm
      _ ≤ |γ - M| * (k : ℚ) := mul_le_mul_of_nonneg_left hk_ge1 (abs_nonneg _)
  have hprod : (|β| + |γ - M| + 1) * (k : ℚ) < (α_pos * (k : ℚ)) * (k : ℚ) :=
    mul_lt_mul_of_pos_right hαk (by linarith)
  nlinarith

/-- Rational-axis lattice cancellation: for any `P, Q : ℚ`, there exist integers `X₀, Y₀ : ℤ`
such that `(2 * P) * X₀ + Q * Y₀ = 0`, and if `0 < P` then `1 ≤ Y₀`. -/
lemma exists_int_axis_cancel (P Q : ℚ) (hP : 0 < P) :
    ∃ X₀ Y₀ : ℤ, 1 ≤ Y₀ ∧ (2 * P) * (X₀ : ℚ) + Q * (Y₀ : ℚ) = 0 := by
  let R : ℚ := 2 * P
  have hR_pos : 0 < R := by dsimp [R]; linarith
  let X₀ : ℤ := -(Q.num * (R.den : ℤ))
  let Y₀ : ℤ := R.num * (Q.den : ℤ)
  have hR_num_pos : 1 ≤ R.num := by
    have : 0 < R.num := Rat.num_pos.mpr hR_pos
    omega
  have hQ_den_pos : (1 : ℤ) ≤ (Q.den : ℤ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Q.den_nz
  have hY₀_pos : 1 ≤ Y₀ := by
    dsimp [Y₀]; nlinarith
  refine ⟨X₀, Y₀, hY₀_pos, ?_⟩
  change R * (X₀ : ℚ) + Q * (Y₀ : ℚ) = 0
  dsimp [X₀, Y₀]
  push_cast
  have hR_mul : R * (R.den : ℚ) = (R.num : ℚ) := Rat.mul_den_eq_num R
  have hQ_mul : Q * (Q.den : ℚ) = (Q.num : ℚ) := Rat.mul_den_eq_num Q
  calc
    R * -((Q.num : ℚ) * (R.den : ℚ)) + Q * ((R.num : ℚ) * (Q.den : ℚ))
      = -(R * (R.den : ℚ)) * (Q.num : ℚ) + (Q * (Q.den : ℚ)) * (R.num : ℚ) := by ring
    _ = -(R.num : ℚ) * (Q.num : ℚ) + (Q.num : ℚ) * (R.num : ℚ) := by rw [hR_mul, hQ_mul]
    _ = 0 := by ring

/-- **Unconditional Hyperbolic Unboundedness (`Δ = B² - 4 A C > 0`)**:
Every polynomial `f : BinaryPolynomial` of total degree `≤ 2` with positive homogeneous
discriminant `0 < B² - 4 A C` is unbounded below on `ℤ × ℤ`. -/
theorem not_bddBelow_integerEvaluation_of_pos_discriminant (f : BinaryPolynomial)
    (hdeg : f.totalDegree ≤ 2)
    (hdisc : 0 < f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) ^ 2 -
      4 * f.coeff (Finsupp.single 0 2) * f.coeff (Finsupp.single 1 2)) :
    ¬ BddBelow (Set.range (integerEvaluation f)) := by
  rintro ⟨B_low, hB_low⟩
  have hev := (mvPoly_fin_two_deg_le_two_eval f hdeg).2
  let A := f.coeff (Finsupp.single 0 2)
  let B := f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  let C := f.coeff (Finsupp.single 1 2)
  let D := f.coeff (Finsupp.single 0 1)
  let E := f.coeff (Finsupp.single 1 1)
  let F := f.coeff 0
  let Δ : ℚ := B ^ 2 - 4 * A * C
  have hΔ_pos : 0 < Δ := hdisc
  have hf_val : ∀ x y : ℤ, integerEvaluation f (x, y) =
      A * (x : ℚ) ^ 2 + B * (x : ℚ) * (y : ℚ) + C * (y : ℚ) ^ 2 +
        D * (x : ℚ) + E * (y : ℚ) + F := by
    intro x y
    unfold integerEvaluation evaluation
    exact hev (x : ℚ) (y : ℚ)
  by_cases hA_neg : A < 0
  · obtain ⟨k, hk⟩ := exists_int_quad_lt_of_neg_lead (α_pos := -A) (β := D) (γ := F)
      (M := B_low) (by linarith)
    have hge := hB_low (Set.mem_range_self ((k : ℤ), (0 : ℤ)))
    rw [hf_val (k : ℤ) 0] at hge
    simp only [Int.cast_natCast, Int.cast_zero] at hge
    linarith
  · push Not at hA_neg
    by_cases hA_pos : 0 < A
    · obtain ⟨X₀, Y₀, hY₀_pos, hcancel⟩ := exists_int_axis_cancel A B hA_pos
      have hY₀_q : (1 : ℚ) ≤ (Y₀ : ℚ) := by exact_mod_cast hY₀_pos
      let α_pos : ℚ := (Δ * (Y₀ : ℚ) ^ 2) / (4 * A)
      have hα_pos : 0 < α_pos := by dsimp [α_pos]; positivity
      let β_lin : ℚ := D * (X₀ : ℚ) + E * (Y₀ : ℚ)
      obtain ⟨k, hk⟩ := exists_int_quad_lt_of_neg_lead (α_pos := α_pos) (β := β_lin) (γ := F)
        (M := B_low) hα_pos
      have hge := hB_low (Set.mem_range_self (X₀ * (k : ℤ), Y₀ * (k : ℤ)))
      rw [hf_val (X₀ * (k : ℤ)) (Y₀ * (k : ℤ))] at hge
      push_cast at hge
      have hray_val : A * ((X₀ : ℚ) * (k : ℚ)) ^ 2 +
            B * ((X₀ : ℚ) * (k : ℚ)) * ((Y₀ : ℚ) * (k : ℚ)) +
            C * ((Y₀ : ℚ) * (k : ℚ)) ^ 2 +
            D * ((X₀ : ℚ) * (k : ℚ)) + E * ((Y₀ : ℚ) * (k : ℚ)) + F =
          -α_pos * (k : ℚ) ^ 2 + β_lin * (k : ℚ) + F := by
        have h4A : (4 * A) * (A * ((X₀ : ℚ) * (k : ℚ)) ^ 2 +
            B * ((X₀ : ℚ) * (k : ℚ)) * ((Y₀ : ℚ) * (k : ℚ)) +
            C * ((Y₀ : ℚ) * (k : ℚ)) ^ 2) =
            (((2 * A) * (X₀ : ℚ) + B * (Y₀ : ℚ)) * (k : ℚ)) ^ 2 -
              Δ * (Y₀ : ℚ) ^ 2 * (k : ℚ) ^ 2 := by
          dsimp [Δ]; ring
        rw [hcancel, zero_mul, zero_pow (by decide)] at h4A
        have hquad_part : A * ((X₀ : ℚ) * (k : ℚ)) ^ 2 +
            B * ((X₀ : ℚ) * (k : ℚ)) * ((Y₀ : ℚ) * (k : ℚ)) +
            C * ((Y₀ : ℚ) * (k : ℚ)) ^ 2 = -α_pos * (k : ℚ) ^ 2 := by
          dsimp [α_pos]
          have h4A_ne : 4 * A ≠ 0 := by positivity
          apply mul_left_cancel₀ h4A_ne
          rw [h4A]; field_simp [h4A_ne]; ring
        rw [hquad_part]; dsimp [β_lin]; ring
      rw [hray_val] at hge
      linarith
    · have hA0 : A = 0 := le_antisymm (not_lt.mp hA_pos) hA_neg
      have hB_ne : B ≠ 0 := by
        intro hB0; dsimp [Δ] at hΔ_pos; rw [hB0, hA0] at hΔ_pos; norm_num at hΔ_pos
      by_cases hC_neg : C < 0
      · obtain ⟨k, hk⟩ := exists_int_quad_lt_of_neg_lead (α_pos := -C) (β := E) (γ := F)
          (M := B_low) (by linarith)
        have hge := hB_low (Set.mem_range_self ((0 : ℤ), (k : ℤ)))
        rw [hf_val 0 (k : ℤ)] at hge
        simp only [Int.cast_zero, Int.cast_natCast] at hge
        linarith
      · push Not at hC_neg
        by_cases hC_pos : 0 < C
        · obtain ⟨Y₀, X₀, hX₀_pos, hcancel⟩ := exists_int_axis_cancel C B hC_pos
          have hX₀_q : (1 : ℚ) ≤ (X₀ : ℚ) := by exact_mod_cast hX₀_pos
          let α_pos : ℚ := (B ^ 2 * (X₀ : ℚ) ^ 2) / (4 * C)
          have hα_pos : 0 < α_pos := by
            have hB2_pos : 0 < B ^ 2 := sq_pos_of_ne_zero hB_ne
            dsimp [α_pos]; positivity
          let β_lin : ℚ := D * (X₀ : ℚ) + E * (Y₀ : ℚ)
          obtain ⟨k, hk⟩ := exists_int_quad_lt_of_neg_lead (α_pos := α_pos) (β := β_lin) (γ := F)
            (M := B_low) hα_pos
          have hge := hB_low (Set.mem_range_self (X₀ * (k : ℤ), Y₀ * (k : ℤ)))
          rw [hf_val (X₀ * (k : ℤ)) (Y₀ * (k : ℤ)), hA0] at hge
          push_cast at hge
          have hray_val : 0 * ((X₀ : ℚ) * (k : ℚ)) ^ 2 +
                B * ((X₀ : ℚ) * (k : ℚ)) * ((Y₀ : ℚ) * (k : ℚ)) +
                C * ((Y₀ : ℚ) * (k : ℚ)) ^ 2 +
                D * ((X₀ : ℚ) * (k : ℚ)) + E * ((Y₀ : ℚ) * (k : ℚ)) + F =
              -α_pos * (k : ℚ) ^ 2 + β_lin * (k : ℚ) + F := by
            have h4C : (4 * C) * (B * ((X₀ : ℚ) * (k : ℚ)) * ((Y₀ : ℚ) * (k : ℚ)) +
                C * ((Y₀ : ℚ) * (k : ℚ)) ^ 2) =
                (((2 * C) * (Y₀ : ℚ) + B * (X₀ : ℚ)) * (k : ℚ)) ^ 2 -
                  B ^ 2 * (X₀ : ℚ) ^ 2 * (k : ℚ) ^ 2 := by ring
            rw [hcancel, zero_mul, zero_pow (by decide)] at h4C
            have hquad_part : B * ((X₀ : ℚ) * (k : ℚ)) * ((Y₀ : ℚ) * (k : ℚ)) +
                C * ((Y₀ : ℚ) * (k : ℚ)) ^ 2 = -α_pos * (k : ℚ) ^ 2 := by
              dsimp [α_pos]
              have h4C_ne : 4 * C ≠ 0 := by positivity
              apply mul_left_cancel₀ h4C_ne
              rw [h4C]; field_simp [h4C_ne]; ring
            rw [zero_mul, zero_add, hquad_part]; dsimp [β_lin]; ring
          rw [hray_val] at hge
          linarith
        · -- A = 0, C = 0, B ≠ 0: ray (k, -sign(B) * k)
          have hC0 : C = 0 := le_antisymm (not_lt.mp hC_pos) hC_neg
          rcases lt_or_gt_of_ne hB_ne with hB_neg | hB_pos
          · obtain ⟨k, hk⟩ := exists_int_quad_lt_of_neg_lead (α_pos := -B) (β := D + E) (γ := F)
              (M := B_low) (by linarith)
            have hge := hB_low (Set.mem_range_self ((k : ℤ), (k : ℤ)))
            rw [hf_val (k : ℤ) (k : ℤ), hA0, hC0] at hge
            simp only [Int.cast_natCast] at hge
            linarith [show 0 * (k : ℚ) ^ 2 + B * (k : ℚ) * (k : ℚ) + 0 * (k : ℚ) ^ 2 +
              D * (k : ℚ) + E * (k : ℚ) + F = -(-B) * (k : ℚ) ^ 2 + (D + E) * (k : ℚ) + F by ring]
          · obtain ⟨k, hk⟩ := exists_int_quad_lt_of_neg_lead (α_pos := B) (β := D - E) (γ := F)
              (M := B_low) hB_pos
            have hge := hB_low (Set.mem_range_self ((k : ℤ), -(k : ℤ)))
            rw [hf_val (k : ℤ) (-(k : ℤ)), hA0, hC0] at hge
            push_cast at hge
            linarith [show 0 * (k : ℚ) ^ 2 + B * (k : ℚ) * -(k : ℚ) + 0 * (-(k : ℚ)) ^ 2 +
              D * (k : ℚ) + E * -(k : ℚ) + F = -B * (k : ℚ) ^ 2 + (D - E) * (k : ℚ) + F by ring]

/-- Helper clearing denominators of an affine rational linear form `P * x + Q * y + R_c`:
there exist `M : ℕ` (`1 ≤ M`) and `L : ℤ × ℤ → ℤ` such that
`(M : ℚ) * (P * x + Q * y + R_c) = (L (x, y) : ℚ)`. -/
lemma clear_den_affine_form (P Q R_c : ℚ) :
    ∃ (M : ℕ) (L : ℤ × ℤ → ℤ), 1 ≤ M ∧
      ∀ z : ℤ × ℤ, (M : ℚ) * (P * (z.1 : ℚ) + Q * (z.2 : ℚ) + R_c) = (L z : ℚ) := by
  let M : ℕ := P.den * Q.den * R_c.den
  have hM_pos : 1 ≤ M :=
    Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero P.den_nz) (Nat.pos_of_ne_zero Q.den_nz))
      (Nat.pos_of_ne_zero R_c.den_nz)
  let cP : ℤ := P.num * (Q.den : ℤ) * (R_c.den : ℤ)
  let cQ : ℤ := Q.num * (P.den : ℤ) * (R_c.den : ℤ)
  let cR : ℤ := R_c.num * (P.den : ℤ) * (Q.den : ℤ)
  refine ⟨M, fun z => cP * z.1 + cQ * z.2 + cR, hM_pos, fun z => ?_⟩
  dsimp [M, cP, cQ, cR]
  push_cast
  have hP := Rat.mul_den_eq_num P
  have hQ := Rat.mul_den_eq_num Q
  have hR := Rat.mul_den_eq_num R_c
  calc
    ((P.den : ℚ) * (Q.den : ℚ) * (R_c.den : ℚ)) * (P * (z.1 : ℚ) + Q * (z.2 : ℚ) + R_c)
      = (P * (P.den : ℚ)) * (Q.den : ℚ) * (R_c.den : ℚ) * (z.1 : ℚ) +
        (Q * (Q.den : ℚ)) * (P.den : ℚ) * (R_c.den : ℚ) * (z.2 : ℚ) +
        (R_c * (R_c.den : ℚ)) * (P.den : ℚ) * (Q.den : ℚ) := by ring
    _ = (P.num : ℚ) * (Q.den : ℚ) * (R_c.den : ℚ) * (z.1 : ℚ) +
        (Q.num : ℚ) * (P.den : ℚ) * (R_c.den : ℚ) * (z.2 : ℚ) +
        (R_c.num : ℚ) * (P.den : ℚ) * (Q.den : ℚ) := by rw [hP, hQ, hR]

/-- **Unconditional Parabolic Resolution (`Δ = B² - 4 A C = 0`)**:
Every bounded-below polynomial `f : BinaryPolynomial` of total degree `≤ 2` with vanishing
homogeneous discriminant `B² - 4 A C = 0` satisfies `LandauFew f`. -/
theorem fewIfBelow_of_parabolic_quadratic (f : BinaryPolynomial)
    (hdeg : f.totalDegree ≤ 2)
    (hdisc : f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) ^ 2 -
      4 * f.coeff (Finsupp.single 0 2) * f.coeff (Finsupp.single 1 2) = 0)
    (hbdd : BddBelow (Set.range (integerEvaluation f))) :
    LandauFew f := by
  by_cases hdeg1 : f.totalDegree ≤ 1
  · exact fewIfBelow_of_totalDegree_le_one f hdeg1 hbdd
  · have hdeg2 : f.totalDegree = 2 := by omega
    obtain ⟨hlead, hev⟩ := mvPoly_fin_two_deg_le_two_eval f hdeg
    have hnz := hlead hdeg2
    let A := f.coeff (Finsupp.single 0 2)
    let B := f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
    let C := f.coeff (Finsupp.single 1 2)
    let D := f.coeff (Finsupp.single 0 1)
    let E := f.coeff (Finsupp.single 1 1)
    let F := f.coeff 0
    have hB2 : B ^ 2 = 4 * A * C := by linarith
    have hf_val : ∀ z : ℤ × ℤ, integerEvaluation f z =
        A * (z.1 : ℚ) ^ 2 + B * (z.1 : ℚ) * (z.2 : ℚ) + C * (z.2 : ℚ) ^ 2 +
          D * (z.1 : ℚ) + E * (z.2 : ℚ) + F := by
      intro z; unfold integerEvaluation evaluation; exact hev (z.1 : ℚ) (z.2 : ℚ)
    obtain ⟨B_low, hB_low⟩ := hbdd
    have hA_nn : 0 ≤ A := by
      by_contra hA_neg
      push Not at hA_neg
      obtain ⟨k, hk⟩ := exists_int_quad_lt_of_neg_lead (α_pos := -A) (β := D) (γ := F)
        (M := B_low) (by linarith)
      have hge := hB_low (Set.mem_range_self ((k : ℤ), (0 : ℤ)))
      rw [hf_val ((k : ℤ), 0)] at hge
      simp only [Int.cast_natCast, Int.cast_zero] at hge
      linarith
    have hC_nn : 0 ≤ C := by
      by_contra hC_neg
      push Not at hC_neg
      obtain ⟨k, hk⟩ := exists_int_quad_lt_of_neg_lead (α_pos := -C) (β := E) (γ := F)
        (M := B_low) (by linarith)
      have hge := hB_low (Set.mem_range_self ((0 : ℤ), (k : ℤ)))
      rw [hf_val (0, (k : ℤ))] at hge
      simp only [Int.cast_zero, Int.cast_natCast] at hge
      linarith
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := sq_eq_zero_iff.mp (by rw [hB2, hA0]; ring)
      have hC_ne : C ≠ 0 := by
        rcases hnz with h | h | h
        · exact False.elim (h hA0)
        · exact False.elim (h hB0)
        · exact h
      have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC_ne)
      -- Since A = B = 0, f(x, 0) = D x + F is BddBelow on ℤ, forcing D = 0
      have hD0 : D = 0 := by
        by_contra hD_ne
        rcases lt_or_gt_of_ne hD_ne with hD_neg | hD_pos
        · let x : ℤ := Int.ceil ((B_low - F - 1) / D) + 1
          have hx_gt : (B_low - F - 1) / D < (x : ℚ) := by
            dsimp [x]; push_cast; linarith [Int.le_ceil ((B_low - F - 1) / D)]
          have hDx : D * (x : ℚ) + F < B_low := by
            have := mul_lt_mul_of_neg_left hx_gt hD_neg
            rw [mul_div_cancel₀ _ hD_ne] at this; linarith
          have hge := hB_low (Set.mem_range_self (x, 0))
          rw [hf_val (x, 0), hA0, hB0] at hge; simp only [Int.cast_zero] at hge; linarith
        · let x : ℤ := Int.floor ((B_low - F - 1) / D) - 1
          have hx_lt : (x : ℚ) < (B_low - F - 1) / D := by
            dsimp [x]; push_cast; linarith [Int.floor_le ((B_low - F - 1) / D)]
          have hDx : D * (x : ℚ) + F < B_low := by
            have := mul_lt_mul_of_pos_left hx_lt hD_pos
            rw [mul_div_cancel₀ _ hD_ne] at this; linarith
          have hge := hB_low (Set.mem_range_self (x, 0))
          rw [hf_val (x, 0), hA0, hB0] at hge; simp only [Int.cast_zero] at hge; linarith
      obtain ⟨M, L, hM_pos, hL⟩ := clear_den_affine_form 0 (2 * C) E
      have hM_q_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM_pos
      let q_pos : ℚ := 1 / (4 * C * (M : ℚ) ^ 2)
      have hq_pos : 0 < q_pos := by dsimp [q_pos]; positivity
      let q_shift : ℚ := F - E ^ 2 / (4 * C)
      refine landauFew_of_univariate_int_sq (q_shift := q_shift) f hq_pos L fun z => ?_
      rw [hf_val z, hA0, hB0, hD0]
      have hLz := (hL z).symm
      rw [hLz]
      dsimp [q_pos, q_shift]
      have hC_ne' : C ≠ 0 := hC_pos.ne'
      have hM_ne' : (M : ℚ) ≠ 0 := hM_q_pos.ne'
      field_simp [hC_ne', hM_ne']
      ring
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      obtain ⟨X₀, Y₀, hY₀_pos, hcancel⟩ := exists_int_axis_cancel A B hA_pos
      have hY₀_ne : (Y₀ : ℚ) ≠ 0 := by
        have : (1 : ℚ) ≤ (Y₀ : ℚ) := by exact_mod_cast hY₀_pos
        linarith
      -- Along the kernel line (X₀ * t, Y₀ * t) (t ∈ ℤ), quadratic terms vanish, forcing D X₀ + E Y₀ = 0
      let S_lin : ℚ := D * (X₀ : ℚ) + E * (Y₀ : ℚ)
      have hray_lin : ∀ t : ℤ,
          integerEvaluation f (X₀ * t, Y₀ * t) = S_lin * (t : ℚ) + F := by
        intro t
        rw [hf_val (X₀ * t, Y₀ * t)]
        push_cast
        have h4A : (4 * A) * (A * ((X₀ : ℚ) * (t : ℚ)) ^ 2 +
            B * ((X₀ : ℚ) * (t : ℚ)) * ((Y₀ : ℚ) * (t : ℚ)) +
            C * ((Y₀ : ℚ) * (t : ℚ)) ^ 2) = 0 := by
          calc
            (4 * A) * (A * ((X₀ : ℚ) * (t : ℚ)) ^ 2 +
                B * ((X₀ : ℚ) * (t : ℚ)) * ((Y₀ : ℚ) * (t : ℚ)) +
                C * ((Y₀ : ℚ) * (t : ℚ)) ^ 2)
              = (((2 * A) * (X₀ : ℚ) + B * (Y₀ : ℚ)) * (t : ℚ)) ^ 2 -
                  (B ^ 2 - 4 * A * C) * (Y₀ : ℚ) ^ 2 * (t : ℚ) ^ 2 := by ring
            _ = 0 := by rw [hcancel, hB2]; ring
        have hquad0 : A * ((X₀ : ℚ) * (t : ℚ)) ^ 2 +
            B * ((X₀ : ℚ) * (t : ℚ)) * ((Y₀ : ℚ) * (t : ℚ)) +
            C * ((Y₀ : ℚ) * (t : ℚ)) ^ 2 = 0 :=
          mul_left_cancel₀ (by positivity : 4 * A ≠ 0) (by rwa [mul_zero])
        rw [hquad0]; dsimp [S_lin]; ring
      have hS0 : S_lin = 0 := by
        by_contra hS_ne
        rcases lt_or_gt_of_ne hS_ne with hS_neg | hS_pos
        · let t : ℤ := Int.ceil ((B_low - F - 1) / S_lin) + 1
          have ht_gt : (B_low - F - 1) / S_lin < (t : ℚ) := by
            dsimp [t]; push_cast; linarith [Int.le_ceil ((B_low - F - 1) / S_lin)]
          have hSt : S_lin * (t : ℚ) + F < B_low := by
            have := mul_lt_mul_of_neg_left ht_gt hS_neg
            rw [mul_div_cancel₀ _ hS_ne] at this; linarith
          have hge := hB_low (Set.mem_range_self (X₀ * t, Y₀ * t))
          rw [hray_lin t] at hge; linarith
        · let t : ℤ := Int.floor ((B_low - F - 1) / S_lin) - 1
          have ht_lt : (t : ℚ) < (B_low - F - 1) / S_lin := by
            dsimp [t]; push_cast; linarith [Int.floor_le ((B_low - F - 1) / S_lin)]
          have hSt : S_lin * (t : ℚ) + F < B_low := by
            have := mul_lt_mul_of_pos_left ht_lt hS_pos
            rw [mul_div_cancel₀ _ hS_ne] at this; linarith
          have hge := hB_low (Set.mem_range_self (X₀ * t, Y₀ * t))
          rw [hray_lin t] at hge; linarith
      have h2AE : 2 * A * E = B * D := by
        have h1 : (2 * A * E - B * D) * (Y₀ : ℚ) =
            2 * A * S_lin - D * ((2 * A) * (X₀ : ℚ) + B * (Y₀ : ℚ)) := by
          dsimp [S_lin]; ring
        rw [hS0, hcancel] at h1
        have h2 : (2 * A * E - B * D) * (Y₀ : ℚ) = 0 := by linarith
        linarith [(mul_eq_zero.mp h2).resolve_right hY₀_ne]
      obtain ⟨M, L, hM_pos, hL⟩ := clear_den_affine_form (2 * A) B D
      have hM_q_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM_pos
      let q_pos : ℚ := 1 / (4 * A * (M : ℚ) ^ 2)
      have hq_pos : 0 < q_pos := by dsimp [q_pos]; positivity
      let q_shift : ℚ := F - D ^ 2 / (4 * A)
      refine landauFew_of_univariate_int_sq (q_shift := q_shift) f hq_pos L fun z => ?_
      rw [hf_val z, ← hL z]
      dsimp [q_pos, q_shift]
      have hA_ne' : A ≠ 0 := hA_pos.ne'
      have hM_ne' : (M : ℚ) ≠ 0 := hM_q_pos.ne'
      have h4A_id : (4 * A) * (A * (z.1 : ℚ) ^ 2 + B * (z.1 : ℚ) * (z.2 : ℚ) +
          C * (z.2 : ℚ) ^ 2 + D * (z.1 : ℚ) + E * (z.2 : ℚ) + F) =
          (2 * A * (z.1 : ℚ) + B * (z.2 : ℚ) + D) ^ 2 + (4 * A * F - D ^ 2) := by
        linear_combination -(z.2 : ℚ) ^ 2 * hB2 + 2 * (z.2 : ℚ) * h2AE
      apply mul_left_cancel₀ (by positivity : 4 * A ≠ 0)
      rw [h4A_id]
      field_simp [hA_ne', hM_ne']

/-! ## Section 3: Exact Equivalence of Degree-`≤ 2` `FewIfBelow` with Canonical Norm Forms -/

/-- Canonical positive-definite binary quadratic norm-form polynomial `X₀² + D · X₁²` (`1 ≤ D`). -/
noncomputable def normFormPoly (D : ℕ) : BinaryPolynomial :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.C (D : ℚ) * MvPolynomial.X 1 ^ 2

/-- Landau-Bernays `O(N / √(log N))` value-density statement on canonical positive-definite norm
forms `u² + D v²` (`1 ≤ D`). -/
def NormFormLandauFew : Prop :=
  ∀ D : ℕ, 1 ≤ D → LandauFew (normFormPoly D)

lemma normFormPoly_eval (D : ℕ) (z : ℤ × ℤ) :
    integerEvaluation (normFormPoly D) z = (z.1 : ℚ) ^ 2 + (D : ℚ) * (z.2 : ℚ) ^ 2 := by
  unfold integerEvaluation evaluation normFormPoly
  simp

lemma normFormPoly_totalDegree_le_two (D : ℕ) :
    (normFormPoly D).totalDegree ≤ 2 := by
  unfold normFormPoly
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · simp
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_X_pow (R := ℚ) (1 : Fin 2) 2).le

lemma normFormPoly_bddBelow (D : ℕ) :
    BddBelow (Set.range (integerEvaluation (normFormPoly D))) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨z, rfl⟩
  rw [normFormPoly_eval]
  positivity

/-- Clear denominators of all six rational coefficients `(A, B, C, D, E, F)` simultaneously. -/
lemma clear_den_six_rat (A B C D E F : ℚ) :
    ∃ (M : ℕ) (a b c d e f₀ : ℤ), 1 ≤ M ∧
      (M : ℚ) * A = (a : ℚ) ∧ (M : ℚ) * B = (b : ℚ) ∧ (M : ℚ) * C = (c : ℚ) ∧
      (M : ℚ) * D = (d : ℚ) ∧ (M : ℚ) * E = (e : ℚ) ∧ (M : ℚ) * F = (f₀ : ℚ) := by
  let M : ℕ := A.den * B.den * C.den * D.den * E.den * F.den
  have hM_pos : 1 ≤ M :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.pos_of_ne_zero A.den_nz) (Nat.pos_of_ne_zero B.den_nz))
      (Nat.pos_of_ne_zero C.den_nz)) (Nat.pos_of_ne_zero D.den_nz))
      (Nat.pos_of_ne_zero E.den_nz)) (Nat.pos_of_ne_zero F.den_nz)
  refine ⟨M,
    A.num * (B.den : ℤ) * (C.den : ℤ) * (D.den : ℤ) * (E.den : ℤ) * (F.den : ℤ),
    B.num * (A.den : ℤ) * (C.den : ℤ) * (D.den : ℤ) * (E.den : ℤ) * (F.den : ℤ),
    C.num * (A.den : ℤ) * (B.den : ℤ) * (D.den : ℤ) * (E.den : ℤ) * (F.den : ℤ),
    D.num * (A.den : ℤ) * (B.den : ℤ) * (C.den : ℤ) * (E.den : ℤ) * (F.den : ℤ),
    E.num * (A.den : ℤ) * (B.den : ℤ) * (C.den : ℤ) * (D.den : ℤ) * (F.den : ℤ),
    F.num * (A.den : ℤ) * (B.den : ℤ) * (C.den : ℤ) * (D.den : ℤ) * (E.den : ℤ),
    hM_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [M]; push_cast
    calc ((A.den : ℚ) * B.den * C.den * D.den * E.den * F.den) * A
        = (A * A.den) * B.den * C.den * D.den * E.den * F.den := by ring
      _ = _ := by rw [Rat.mul_den_eq_num A]
  · dsimp [M]; push_cast
    calc ((A.den : ℚ) * B.den * C.den * D.den * E.den * F.den) * B
        = (B * B.den) * A.den * C.den * D.den * E.den * F.den := by ring
      _ = _ := by rw [Rat.mul_den_eq_num B]
  · dsimp [M]; push_cast
    calc ((A.den : ℚ) * B.den * C.den * D.den * E.den * F.den) * C
        = (C * C.den) * A.den * B.den * D.den * E.den * F.den := by ring
      _ = _ := by rw [Rat.mul_den_eq_num C]
  · dsimp [M]; push_cast
    calc ((A.den : ℚ) * B.den * C.den * D.den * E.den * F.den) * D
        = (D * D.den) * A.den * B.den * C.den * E.den * F.den := by ring
      _ = _ := by rw [Rat.mul_den_eq_num D]
  · dsimp [M]; push_cast
    calc ((A.den : ℚ) * B.den * C.den * D.den * E.den * F.den) * E
        = (E * E.den) * A.den * B.den * C.den * D.den * F.den := by ring
      _ = _ := by rw [Rat.mul_den_eq_num E]
  · dsimp [M]; push_cast
    calc ((A.den : ℚ) * B.den * C.den * D.den * E.den * F.den) * F
        = (F * F.den) * A.den * B.den * C.den * D.den * E.den := by ring
      _ = _ := by rw [Rat.mul_den_eq_num F]

/-- **Exact Non-Weakening Equivalence for Degree-`≤ 2` `FewIfBelow`**:
Alpöge's `FewIfBelow` restricted to all bivariate rational polynomials of total degree `≤ 2` is
unconditionally equivalent (`↔`) to `NormFormLandauFew` (`LandauFew (X₀² + D X₁²)` for all `1 ≤ D`). -/
theorem fewIfBelow_totalDegree_le_two_iff_normFormLandauFew :
    (∀ f : BinaryPolynomial,
      f.totalDegree ≤ 2 →
      BddBelow (Set.range (integerEvaluation f)) →
      LandauFew f) ↔
    NormFormLandauFew := by
  constructor
  · intro hall D _hD
    exact hall (normFormPoly D) (normFormPoly_totalDegree_le_two D) (normFormPoly_bddBelow D)
  · intro hnorm f hdeg hbdd
    by_cases hdeg1 : f.totalDegree ≤ 1
    · exact fewIfBelow_of_totalDegree_le_one f hdeg1 hbdd
    · let A := f.coeff (Finsupp.single 0 2)
      let B := f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
      let C := f.coeff (Finsupp.single 1 2)
      let D := f.coeff (Finsupp.single 0 1)
      let E := f.coeff (Finsupp.single 1 1)
      let F := f.coeff 0
      let Δ : ℚ := B ^ 2 - 4 * A * C
      rcases lt_trichotomy Δ 0 with hΔ_neg | hΔ_zero | hΔ_pos
      · -- Elliptic case Δ < 0: complete the square over ℤ into u² + D₀ v²
        have hev := (mvPoly_fin_two_deg_le_two_eval f hdeg).2
        have hf_val : ∀ z : ℤ × ℤ, integerEvaluation f z =
            A * (z.1 : ℚ) ^ 2 + B * (z.1 : ℚ) * (z.2 : ℚ) + C * (z.2 : ℚ) ^ 2 +
              D * (z.1 : ℚ) + E * (z.2 : ℚ) + F := by
          intro z; unfold integerEvaluation evaluation; exact hev (z.1 : ℚ) (z.2 : ℚ)
        have hAC_pos : 0 < 4 * A * C := by dsimp [Δ] at hΔ_neg; nlinarith [sq_nonneg B]
        have hA_ne : A ≠ 0 := by intro h0; rw [h0] at hAC_pos; norm_num at hAC_pos
        have hA_pos : 0 < A := by
          rcases lt_or_gt_of_ne hA_ne with hA_neg | hA_pos
          · exfalso
            obtain ⟨B_low, hB_low⟩ := hbdd
            obtain ⟨k, hk⟩ := exists_int_quad_lt_of_neg_lead (α_pos := -A) (β := D) (γ := F)
              (M := B_low) (by linarith)
            have hge := hB_low (Set.mem_range_self ((k : ℤ), (0 : ℤ)))
            rw [hf_val ((k : ℤ), 0)] at hge
            simp only [Int.cast_natCast, Int.cast_zero] at hge
            linarith
          · exact hA_pos
        obtain ⟨M, a, b, c, d, e, f₀, hM_pos, hMA, hMB, hMC, hMD, hME, hMF⟩ :=
          clear_den_six_rat A B C D E F
        have hM_q_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM_pos
        have ha_pos : 1 ≤ a := by
          have ha_q_pos : (0 : ℚ) < (a : ℚ) := by rw [← hMA]; positivity
          have : 0 < a := by exact_mod_cast ha_q_pos
          omega
        have hdisc_int_neg : b ^ 2 - 4 * a * c < 0 := by
          have hq : ((b ^ 2 - 4 * a * c : ℤ) : ℚ) = (M : ℚ) ^ 2 * Δ := by
            push_cast; rw [← hMA, ← hMB, ← hMC]; dsimp [Δ]; ring
          have hneg_q : ((b ^ 2 - 4 * a * c : ℤ) : ℚ) < 0 := by
            rw [hq]; exact mul_neg_of_pos_of_neg (by positivity) hΔ_neg
          exact_mod_cast hneg_q
        let D₀ : ℕ := (4 * a * c - b ^ 2).toNat
        have hD₀_cast : (D₀ : ℤ) = 4 * a * c - b ^ 2 := Int.toNat_of_nonneg (by omega)
        have hD₀_pos : 1 ≤ D₀ := by omega
        let Φ : ℤ × ℤ → ℤ × ℤ := fun z =>
          ((D₀ : ℤ) * z.2 + (2 * a * e - b * d), 2 * a * z.1 + b * z.2 + d)
        let C_rem : ℤ := (2 * a * e - b * d) ^ 2 + (D₀ : ℤ) * d ^ 2 - 4 * a * (D₀ : ℤ) * f₀
        have hint_comp : ∀ z : ℤ × ℤ,
            (Φ z).1 ^ 2 + (D₀ : ℤ) * (Φ z).2 ^ 2 =
              4 * a * (D₀ : ℤ) * (a * z.1 ^ 2 + b * z.1 * z.2 + c * z.2 ^ 2 +
                d * z.1 + e * z.2 + f₀) + C_rem := by
          intro z
          dsimp [Φ, C_rem]
          linear_combination ((z.2 : ℤ) ^ 2 * (D₀ : ℤ)) * hD₀_cast
        let denom : ℚ := 4 * (a : ℚ) * (D₀ : ℚ) * (M : ℚ)
        have hdenom_pos : 0 < denom := by
          have ha_q : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha_pos
          have hD₀_q : (0 : ℚ) < (D₀ : ℚ) := by exact_mod_cast hD₀_pos
          dsimp [denom]; positivity
        let q_pos : ℚ := 1 / denom
        have hq_pos : 0 < q_pos := by dsimp [q_pos]; positivity
        let q_shift : ℚ := -(C_rem : ℚ) / denom
        refine landauFew_of_affine_pullback (q_shift := q_shift) hq_pos Φ (fun z => ?_) (hnorm D₀ hD₀_pos)
        rw [normFormPoly_eval, hf_val z]
        have hMf : (M : ℚ) * (A * (z.1 : ℚ) ^ 2 + B * (z.1 : ℚ) * (z.2 : ℚ) + C * (z.2 : ℚ) ^ 2 +
            D * (z.1 : ℚ) + E * (z.2 : ℚ) + F) =
            ((a * z.1 ^ 2 + b * z.1 * z.2 + c * z.2 ^ 2 + d * z.1 + e * z.2 + f₀ : ℤ) : ℚ) := by
          push_cast
          rw [← hMA, ← hMB, ← hMC, ← hMD, ← hME, ← hMF]; ring
        have hcomp_q : ((Φ z).1 : ℚ) ^ 2 + (D₀ : ℚ) * ((Φ z).2 : ℚ) ^ 2 =
            4 * (a : ℚ) * (D₀ : ℚ) * ((M : ℚ) * (A * (z.1 : ℚ) ^ 2 + B * (z.1 : ℚ) * (z.2 : ℚ) +
              C * (z.2 : ℚ) ^ 2 + D * (z.1 : ℚ) + E * (z.2 : ℚ) + F)) + (C_rem : ℚ) := by
          rw [hMf]
          exact_mod_cast hint_comp z
        dsimp [q_pos, q_shift, denom]
        apply mul_left_cancel₀ hdenom_pos.ne'
        dsimp [denom] at hdenom_pos ⊢
        field_simp [hdenom_pos.ne']
        linarith
      · exact fewIfBelow_of_parabolic_quadratic f hdeg hΔ_zero hbdd
      · exact False.elim (not_bddBelow_integerEvaluation_of_pos_discriminant f hdeg hΔ_pos hbdd)

end TruthMines.PolynomialValuesSectorCollapseAndQuadraticFew
